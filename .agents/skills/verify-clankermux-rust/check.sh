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

inputs() (
  cd "$repo"
  if [[ -e .git ]] && head=$(git rev-parse HEAD) && changes=$(git status --porcelain --untracked-files=normal); then
    if [[ -n $changes ]]; then state=dirty; else state=clean; fi
    echo "Source and proofs: $head ($state)"
  else
    echo "Source and proof revision unknown; not a sync point"
  fi
  printf "%s: " "$RUSTUP_TOOLCHAIN"
  rustc --version
  aeneas -version
  printf "Charon "
  charon version
  lean --version
  sha256sum .github/workflows/release.yml Cargo.{toml,lock} crates/{proto,client,server,clankermux}/Cargo.toml .cargo/config.toml
  local roots=(.agents/skills/verify-clankermux-rust crates/server/src crates/clankermux/src)
  if [[ -d spec ]]; then roots+=(spec); fi
  find "${roots[@]}" -type f -print0 | LC_ALL=C sort -z | xargs -0 sha256sum
)
inputs > "$out/inputs"
python3 "$skill/ExitProducers.py"

(
  cd "$out"
  mkdir Utf8Step
  python3 "$skill/chunk.py" "$(rustc --print sysroot)/lib/rustlib/src/rust/library" | tee sources
)
spec/check.sh "$out"
cp crates/server/src/{stream,attach,control,wait,vt,registry,session,park,records,commands,log,ws,registry/runner}.rs "$out/"
cp crates/clankermux/src/main.rs "$out/cli-main.rs"
cp crates/clankermux/src/attach.rs "$out/cli-attach.rs"
cp crates/clankermux/src/attach/activity.rs "$out/cli-activity.rs"
cp crates/server/src/lib.rs "$out/server-lib.rs"
cp crates/server/src/pty.rs "$out/server-pty.rs"
cp crates/server/src/connection.rs "$out/server-connection.rs"
cp crates/server/src/cache.rs "$out/"
cp crates/server/src/read.rs "$out/server-read.rs"
cp crates/client/src/{attachment,connection,queue,expect}.rs "$out/"
cp crates/client/src/vt.rs "$out/outer_vt.rs"
cp crates/ghostty-vt/src/{formatter,terminal,keys}.rs "$out/"
cp crates/ghostty-vt/src/error.rs "$out/ghostty-error.rs"
cp crates/ghostty-vt/src/lib.rs "$out/ghostty-lib.rs"
cp crates/ghostty-vt-sys/build.rs "$out/ghostty-build.rs"
cp crates/ghostty-vt-sys/src/lib.rs "$out/ghostty-sys.rs"
cp crates/ghostty-vt-sys/src/bindings.rs "$out/"
cp vendor/libghostty-vt/LIB_VERSION "$out/"
cp crates/ghostty-vt/src/snapshot.rs "$out/native.rs"
cp -R crates/proto/src "$out/proto"
mkdir "$out/vectors"
cp crates/proto/vectors/messages.json "$out/vectors/"
(
  cd "$out"
  python3 "$skill/snapshot.py"
  python3 "$skill/reader_budget.py"
  sha256sum *.rs proto/*.rs vectors/messages.json LIB_VERSION | tee -a sources
  python3 "$skill/gate.py"
  python3 "$skill/pending.py"
  python3 "$skill/send.py"
  python3 "$skill/settings.py"
  python3 "$skill/consumer.py"
  python3 "$skill/budget.py"
  python3 "$skill/pump.py"
  python3 "$skill/greeting.py"
  python3 "$skill/accept.py"
  python3 "$skill/inbox.py"
  python3 "$skill/arrival.py"
  python3 "$skill/settle.py"
  python3 "$skill/cli_link.py"
  python3 "$skill/outer.py"
  python3 "$skill/terminate.py"
  python3 "$skill/client_step.py"
  python3 "$skill/session.py"
  python3 "$skill/StreamSource.py"
  python3 "$skill/input.py"
  python3 "$skill/channel.py"
  python3 "$skill/turn.py"
  python3 "$skill/plain.py"
  python3 "$skill/decision.py"
  python3 "$skill/history.py"
  python3 "$skill/log.py"
  python3 "$skill/event.py"
  python3 "$skill/status.py"
  python3 "$skill/pages.py"
  python3 "$skill/SnapshotCapture.py"
  python3 "$skill/Activation.py"
  python3 "$skill/registry_ids.py"
  python3 "$skill/opening.py"
  python3 "$skill/dispatch.py"
  python3 "$skill/carrier.py"
  python3 "$skill/publication.py"
  python3 "$skill/read.py"
  python3 "$skill/last.py"
  echo 'include!("last-replay.rs");' >>read.rs
  python3 "$skill/recovery.py"
  python3 -B "$skill/restore.py"
  python3 "$skill/signals.py"
  python3 "$skill/child.py"
)
proto_hash=$(cd "$out" && sha256sum proto/*.rs vectors/messages.json | sha256sum | cut -d' ' -f1)
cargo rustc --lib --locked --ignore-rust-version -p jiff --message-format=json >"$out/jiff.json"
cargo rustc --lib --locked --ignore-rust-version -p rustix --message-format=json -- \
  -Zalways-encode-mir >"$out/rustix.json"
cargo rustc --lib --locked --ignore-rust-version -p regex --message-format=json >"$out/regex.json"
cargo rustc --lib --locked --ignore-rust-version -p tokio --message-format=json >"$out/tokio.json"
cargo rustc --lib --locked --ignore-rust-version -p proto --message-format=json -- \
  -Zalways-encode-mir -Cmetadata="$proto_hash" >"$out/build.json"
jq -r 'select(.reason == "compiler-message") | .message.rendered' "$out/build.json" "$out/tokio.json" "$out/regex.json" "$out/jiff.json" "$out/rustix.json" > "$out/compiler.log"
if [[ -s $out/compiler.log ]]; then cat "$out/compiler.log" >&2; exit 1; fi
metadata() {
  local file build=${2:-build}
  file=$(jq -r --arg name "$1" \
    'select(.target.name == $name) | .filenames[] | select(endswith(".rmeta"))' "$out/$build.json")
  test -f "$file" || { echo "Expected one $1 metadata file" >&2; return 1; }
  echo "$file"
}
proto=$(metadata proto)
args=()
for dir in "$CARGO_TARGET_DIR"/debug/build/*/*/out; do
  args+=(-L "dependency=$dir")
done

cd "$out"
cp "$skill"/{entry.rs,Library.lean,Proof.lean,Wait.lean,Filter.lean,Push.lean,Trim.lean,Literal.lean,Search.lean,Journal.lean,Subscription.lean,Viewport.lean,Size.lean,Resize.lean,resize.rs,Tail.lean,Frames.lean,Reconnect.lean,Batch.lean,Backedge.lean,Native.lean,Finality.lean,StreamProof.lean} .
extract() {
  local model=$1
  shift
  charon rustc --preset aeneas --sysroot default --dest-file "$model.llbc" \
    --rustc-arg=--error-format=short "$@" > "$model.charon" 2>&1 || {
    cat "$model.charon" >&2
    exit 1
  }
}

mkdir Model
cp "$skill"/Model/{TypesExternal,FunsExternal}.lean Model/
cp "$skill"/Pages*.lean "$skill"/Publication*.lean .
cat "$skill/Publications/TypesExternal.lean" >> Model/TypesExternal.lean
cat "$skill/Publications/FunsExternal.lean" >> Model/FunsExternal.lean
extract Model \
  --start-from crate::_::batch --start-from crate::_::fresh \
  --opaque crate::opening::printable --include core::option::_::as_deref --include core::option::_::is_some_and \
  --start-from crate::opening::_::decode --start-from crate::opening::_::validate --start-from crate::opening::_::reserve \
  --start-from crate::opening::capacity --start-from crate::opening::report --start-from crate::opening::_::send_attached \
  --start-from crate::opening::register --start-from crate::opening::offer --start-from crate::opening::_::start \
  --start-from crate::activation::_::withdraw --start-from crate::activation::fields --start-from crate::activation::summary \
  --start-from crate::activation::begin --start-from crate::activation::_::commit_chunk --start-from crate::activation::_::after --start-from crate::activation::last \
  --start-from crate::snapshot_capture::cache_hit --start-from crate::snapshot_capture::after_insert \
  --start-from crate::snapshot_capture::normalized \
  --start-from crate::snapshot_capture::path --start-from crate::snapshot_capture::take \
  --start-from crate::snapshot_capture::request --start-from crate::snapshot_capture::settings \
  --start-from crate::snapshot_capture::retry_window --start-from crate::snapshot_capture::encode \
  --start-from crate::snapshot_capture::finish --start-from crate::snapshot_capture::_::initial \
  --start-from crate::snapshot_capture::_::output --start-from crate::snapshot_capture::_::resize_to \
  --start-from crate::snapshot_capture::_::set_profile --start-from crate::snapshot_capture::_::end \
  --start-from crate::snapshot_capture::_::reset --start-from crate::snapshot_capture::_::read_park \
  --start-from crate::last::last_command_bytes --start-from crate::read::last_replay::replay \
  --include core::result::_::map_err --exclude core::slice::iter::_::find \
  --start-from crate::size::submit --start-from crate::size::selected \
  --include core::option::_::and_then \
  --start-from crate::pages::dispatch --opaque crate::pages::Codec \
  --opaque crate::pages::_::range --opaque crate::pages::_::find_row --opaque crate::pages::_::filter_map \
  --opaque crate::pages::_::clone --opaque crate::pages::serde_json::to_writer \
  --include core::option::_::cloned \
  --start-from crate::journal::piece::write --start-from crate::journal::publication \
  --opaque crate::journal::publication::_::get \
  --include core::option::_::is_some_and \
  --opaque crate::journal::publication::Slots \
  --opaque crate::journal::publication::retain --opaque crate::journal::literal \
  --opaque crate::journal::publication::closed_text --opaque crate::journal::publication::error_text \
  --start-from crate::plain::decision::_::new \
  --start-from crate::plain::decision::anchor \
  --start-from crate::plain::decision::_::for_send \
  --start-from crate::plain::decision::_::observe \
  --start-from crate::plain::decision::_::resolve \
  --opaque crate::plain::decision::_::app \
  --exclude core::slice::iter::_::find \
  --start-from crate::roots --start-from crate::plain::_::resolve \
  --start-from crate::plain::_::unscanned --include core::option::_::as_ref --opaque memchr::memmem::find \
  --start-from crate::plain::_::scan --start-from crate::plain::_::trim \
  --start-from crate::reconnect::open --start-from crate::reconnect::resume_session \
  --start-from crate::_::gap --include core::option::_::filter \
  --start-from crate::read::_::of --start-from crate::read::format_of \
  --start-from crate::size_default --include proto::message::_::default --include core::option::_::unwrap_or_default \
  --start-from crate::read::_::new --start-from crate::read::_::plain_window \
  --start-from crate::accept::_::parsed --include core::hint::must_use \
  --start-from crate::size::check_size --start-from crate::size::validate --start-from crate::size::explicit \
  --start-from crate::size::queue --start-from crate::size::wake --start-from crate::size::record \
  --start-from crate::size::_::set_policy --start-from crate::size::_::remove_attachment \
  --start-from crate::source::create --start-from crate::source::_::output \
  --start-from crate::size::_::apply_report --start-from crate::resize::_::resize_to \
  --include core::option::_::clone --include core::option::_::or \
  --include core::tuple::_::ne --include proto::message::_::eq \
  --start-from crate::size::_::decide --include core::iter::traits::iterator::Iterator::filter_map \
  --include core::iter::adapters::filter_map::FilterMap --include core::iter::adapters::filter_map::_::new \
  --start-from crate::journal::init --start-from crate::journal::_::emit \
  --start-from crate::journal::_::select --start-from crate::journal::request \
  --opaque crate::journal::_::clone --opaque crate::journal::_::send \
  --opaque crate::journal::ahead --opaque crate::journal::_::reply --opaque crate::journal::_::reject \
  --start-from crate::journal::_::subscribe --include core::bool::_::then_some \
  --include core::option::_::default --include core::option::_::branch --include proto::limits::cap \
  --include proto::frame::OUTPUT_OFFSET_LEN --include proto::message::_::clone -- \
  --crate-type lib --edition 2024 -A dead_code --extern "proto=$proto" --extern "memchr=$(metadata memchr)" --extern "regex=$(metadata regex regex)" --extern "tokio=$(metadata tokio tokio)" "${args[@]}" entry.rs
translate() {
  local model=$1 log=$1.log
  shift
  local options=()
  if [[ $model == Packet ]]; then options=(-namespace Packed); fi
  if [[ $model == OptimizedWire ]]; then options=(-namespace Optimized); fi
  if [[ $model == History ]]; then options=(-namespace Saved); fi
  if [[ $model == Held || $model == WriteTurn || $model == Regions || $model == Direct || $model == Palette || $model == ClientStep || $model == Terminate || $model == Outer || $model == KeyScan || $model == KeyShape || $model == KeyRoute || $model == ActivityModel ]]; then options=(-loops-to-rec); fi
  aeneas -no-progress-bar -filter-trait-methods -backend lean -split-files "${options[@]}" -dest "$model" "$model.llbc" > "$log" 2>&1 || {
    tail -20 "$log"
    exit 1
  }
  python3 "$skill/diagnostics.py" "$model" | tee -a diagnostics
  compile "$model" "$@"
}
compile() {
  local model=$1 name
  shift
  for name in "$@"; do
    lean -DwarningAsError=true -o "$model/$name.olean" "$model/$name.lean"
  done
}
lean -DwarningAsError=true -o Library.olean Library.lean
audit() {
  local file=$1 claim axioms
  shift
  for claim in "$@"; do
    echo "#print axioms $claim" >> "$file.lean"
    axioms="propext, Classical.choice, Quot.sound"
    if [[ $claim == OrderLedger.empty || $claim == V2.Summary.restrict || $claim == V2.Summary.changed ||
          $claim == V2.Summary.afterPage || $claim == V2.Summary.reversion ||
          $claim == V2.Refresh.replay || $claim == V2.Refresh.applied ||
          $claim == V2.Queries.cleared || $claim == V2.Queries.replace || $claim == V2.Queries.omitted ||
          $claim == RGBProof.fields || $claim == PaletteProof.raw ||
          $claim == V2.Queries.noRead || $claim == QueryProof.fields ||
          $claim == OpenProof.fields || $claim == V2.Opening.Registry.wrap ||
          $claim == ReadProof.format || $claim == V2.Payload.uniqueErrors ||
          $claim == Wait.recordProjection ||
          $claim == V2.Signals.cleanup ||
          $claim == V2.Channels.rollover || $claim == V2.Channels.replaced ||
          $claim == V2.Restore.admitted || $claim == V2.Restore.resets ||
          $claim == V2.Restore.selected || $claim == V2.Restore.ignoresStale ||
          $claim == V2.Parking.activity || $claim == V2.Parking.neverManaged ||
          $claim == V2.Parking.editFinal || $claim == V2.Parking.metadataRetry ||
          $claim == V2.Persist.emptyFallback || $claim == V2.Persist.transfer ||
          $claim == V2.Publication.attentionChanged || $claim == V2.Publication.uniqueNames ||
          $claim == V2.Carrier.localTLS || $claim == V2.Carrier.tcpNeedsTailnet ||
          $claim == V2.Carrier.timeout || $claim == V2.Carrier.explicit || $claim == V2.Carrier.needsAddress ||
          $claim == V2.Channel.endRace ||
          $claim == V2.Dispatch.subscription || $claim == V2.Dispatch.rejected || $claim == Operation.readArgs ||
          $claim == V2.Param.absent || $claim == V2.Param.absentLeft ||
          $claim == V2.Limits.outputRoom || $claim == V2.Limits.controlFits ||
          $claim == V2.Withdrawal.removed || $claim == Sizing.eqID ||
          $claim == V2.Limits.frameFits32 || $claim == V2.headerWidths || $claim == V2.offsetLength ||
          $claim == V2.Method.uniqueNames || $claim == V2.ErrorCode.uniqueNames ||
          $claim == TerminateProof.reasonFields ||
          $claim == V2.Client.WebMount.independent || $claim == V2.Client.WebMount.markers || $claim == V2.Client.WebMount.Observed.missing ||
          $claim == V2.Client.Pump.buffered || $claim == V2.Client.Greeting.noFlush ||
          $claim == V2.Client.Arrival.addressed || $claim == V2.Client.Settlement.delivered ||
          $claim == V2.Client.Outbox.race || $claim == V2.Client.Outgoing.cleanup ||
          $claim == V2.Client.Handshake.zero ||
          $claim == V2.Client.Handshake.resume ||
          $claim == Screen.fields ||
          $claim == ReportProof.projection || $claim == Observed.reasonProjection ||
          $claim == Shell.projection || $claim == V2.Command.Observed.stale || $claim == V2.MarkerFile.persisted ||
          $claim == V2.SnapshotCapture.coherent ||
          $claim == V2.Queries.reported || $claim == V2.Queries.profileDefaults ||
          $claim == V2.StreamSource.exampleSignal || $claim == V2.Launch.parkable ||
          $claim == V2.Lifecycle.plain || $claim == V2.Lifecycle.created || $claim == V2.Lifecycle.hidden ||
          $claim == V2.RestoreBudget.examples ||
          $claim == V2.Read.defaults || $claim == Rendezvous.sameFrame ||
          $claim == V2.Client.CliLink.takeover || $claim == V2.Client.CliLink.outcomes ||
          $claim == V2.Serve.tie || $claim == V2.Writer.interrupted || $claim == V2.Writer.Traffic.run ||
          $claim == Admission.errorName || $claim == V2.Inbox.exactFit || $claim == V2.Client.discarded || $claim == ClientReply.reasons || $claim == V2.FrameKind.uniqueNames || $claim == V2.headerLength ||
          $claim == Payload.profileProjection || $claim == Follow.byteValue || $claim == kindFrameType || $claim == frameTypeKind ]]; then
      echo "'$claim' does not depend on any axioms" >> "$file.expected"
      continue
    elif [[ $claim == SummaryDrain.eventBijective || $claim == SummaryDrain.order ||
          $claim == OrderMap.read || $claim == OrderMap.untouched || $claim == OrderLedger.grant ||
          $claim == OrderState.Source.identifier || $claim == OrderState.Source.atStamp ||
          $claim == OrderState.listed || $claim == OrderState.home || $claim == OrderState.Valid.initial ||
          $claim == OrderState.Valid.grant || $claim == V2.Summary.selected || $claim == V2.Summary.exit ||
          $claim == ExitSeal.captured || $claim == ExitChoice.choice || $claim == ExitChoice.substitute ||
          $claim == V2.ExitOrder.absent || $claim == V2.ExitOrder.race || $claim == V2.ExitOrder.startup ||
          $claim == V2.Shutdown.blockedAdmission ||
          $claim == V2.Refresh.restart || $claim == V2.Refresh.resumed ||
          $claim == V2.Client.Scoped.decision || $claim == V2.Client.WebMount.sends || $claim == V2.Client.WebMount.sameDefaults || $claim == V2.Client.WebMount.before ||
          $claim == V2.Refresh.prefixApplied || $claim == ConsumerProof.fields ||
          $claim == SendProof.fields || $claim == V2.Dispatch.scheduling || $claim == Operation.selected ||
          $claim == WriterServeProof.distinctHandles || $claim == Slots.retained ||
          $claim == V2.RestoreBudget.interleaved ||
          $claim == V2.Carrier.override || $claim == V2.Carrier.noCommand ||
          $claim == ActivationProof.actions || $claim == OpenProof.grow || $claim == V2.Activation.deferred ||
          $claim == V2.Opening.expired || $claim == V2.Opening.noReport ||
          $claim == V2.Read.rejoinLines || $claim == ReadCharges.table || $claim == Utf8Width.table ||
          $claim == Wait.SameArm.preserves || $claim == V2.Wait.exitWins || $claim == V2.Wait.floorBound ||
          $claim == Wait.outputSome || $claim == Wait.shift ||
          $claim == Wait.sameClock || $claim == V2.Recent.newest || $claim == V2.Recent.longest || $claim == RecentProof.empty ||
          $claim == V2.Last.prompt || $claim == V2.Last.marked ||
          $claim == V2.Signals.existingGroup || $claim == V2.Signals.fallback ||
          $claim == V2.Signals.readyWins || $claim == V2.Signals.escalation ||
          $claim == V2.ChildClock.beforeEOF || $claim == V2.ChildClock.decimals ||
          $claim == V2.ChildClock.noStatus ||
          $claim == V2.Recovery.noRetry || $claim == V2.Recovery.rootListing ||
          $claim == V2.ShutdownGate.channel || $claim == V2.ShutdownGate.remove ||
          $claim == V2.ShutdownGate.pending ||
          $claim == V2.Restore.removed || $claim == V2.Restore.status ||
          $claim == V2.Restore.noTimer || $claim == V2.Restore.gone ||
          $claim == V2.Restore.noRecords || $claim == Restore.rowProjection ||
          $claim == V2.Parking.requestAdmitted || $claim == V2.Persist.xdgPriority ||
          $claim == V2.Persist.restrictiveMask || $claim == V2.Persist.admitted || $claim == V2.Persist.exclusion ||
          $claim == V2.Persist.publication || $claim == V2.Persist.cleanupPreservesPublication ||
          $claim == V2.Persist.keepNewest || $claim == V2.Persist.sweepGate || $claim == V2.Persist.skipNewer ||
          $claim == V2.Persist.snapshotUnchanged || $claim == V2.Persist.syncFailure ||
          $claim == V2.Persist.noPruneOnFailure || $claim == V2.Persist.examples || $claim == V2.SaveCut.editCut ||
          $claim == V2.SaveCut.heldAfterRetirement || $claim == V2.SaveCut.editsAtStop ||
          $claim == V2.SaveCut.forcedSave || $claim == V2.SaveCut.graceAndRetirement ||
          $claim == V2.SaveCut.recheck || $claim == V2.SaveCut.afterRewrite ||
          $claim == V2.Command.stable || $claim == V2.Command.Observed.coalesced ||
          $claim == V2.Command.Observed.redraw || $claim == V2.Read.scrollbackOnly || $claim == V2.Command.latest || $claim == V2.Method.listed || $claim == V2.ErrorCode.listed ||
          $claim == V2.ErrorCode.keeps_iff || $claim == V2.validStream_of_exitIsFinal || $claim == V2.FrameKind.listed ||
          $claim == V2.Log.known || $claim == V2.Log.incompleteRecord || $claim == V2.Log.zeroBytes ||
          $claim == V2.Log.unsavedSignal || $claim == V2.Log.fullWindow || $claim == V2.Log.invalidFirst ||
          $claim == V2.Pending.winner || $claim == V2.Pending.inactive || $claim == V2.Pending.completed ||
          $claim == V2.Pending.persists || $claim == V2.Pending.noLateReply ||
          $claim == V2.Pending.sameSession || $claim == V2.Pending.plain || $claim == V2.Pending.armed ||
          $claim == V2.Instances.packets || $claim == V2.Instances.ignore || $claim == V2.Instances.foreignInstall ||
          $claim == InstanceProof.place || $claim == InstanceProof.present || $claim == InstanceProof.marked ||
          $claim == V2.Channel.absent || $claim == V2.Channel.failedBeforePermission ||
          $claim == V2.Channel.lostBeforeWrite || $claim == V2.Channel.reportsOnlyWhenLive ||
          $claim == V2.Channel.refused || $claim == Receive.converted || $claim == Receive.livePath ||
          $claim == Offer.unrelated ||
          $claim == V2.Writing.fits || $claim == V2.Writing.oversized || $claim == V2.Writing.distinct ||
          $claim == V2.Connection.scopeAdvertised || $claim == V2.Connection.closeDoesNotWrite ||
          $claim == V2.Connection.overflowStops || $claim == V2.Connection.timeoutFirst || $claim == V2.Connection.timerDisabled ||
          $claim == V2.Client.attemptedPrefix || $claim == DetachProof.payload ||
          $claim == V2.Log.noResult || $claim == V2.MarkerFile.publication || $claim == V2.MarkerFile.recovered ||
          $claim == V2.Launch.defaultScreen || $claim == V2.Shutdown.inheritedCancellation ||
          $claim == LaunchCheck.attributes ||
          $claim == V2.Shutdown.watchOrder || $claim == V2.Shutdown.sharedDeadline || $claim == V2.Shutdown.alreadyPublished ||
          $claim == V2.Shutdown.firstTimeout || $claim == V2.Shutdown.closingWatch ||
          $claim == V2.Shutdown.exampleTimeout || $claim == V2.Shutdown.routineTarget ||
          $claim == V2.OutputLog.failedWrite || $claim == V2.OutputLog.chunkRaw ||
          $claim == V2.OutputLog.outputRaw || $claim == V2.OutputLog.unsaved ||
          $claim == V2.Lifecycle.active || $claim == V2.Lifecycle.closed ||
          $claim == V2.Lifecycle.stopPending || $claim == V2.Lifecycle.stopKnown ||
          $claim == V2.Lifecycle.survives || $claim == V2.Lifecycle.retires || $claim == V2.Lifecycle.once ||
          $claim == V2.Lifecycle.savedUsesDisk || $claim == V2.Lifecycle.unsavedAfterRetire ||
          $claim == V2.Lifecycle.repeated || $claim == V2.Lifecycle.keepsResult ||
          $claim == Codec.rest || $claim == V2.Payload.frameAgreement || $claim == V2.FrameKind.serverBit || $claim == V2.track_append ||
          $claim == Pages.projection || $claim == ProgramProof.projection ||
          $claim == V2.Writer.overflow_iff || $claim == V2.Writer.wake_iff ||
          $claim == V2.Writer.Traffic.append || $claim == V2.Writer.Traffic.map ||
          $claim == V2.Writer.Traffic.fifo || $claim == V2.Writer.Run.terminal ||
          $claim == V2.Writer.Queue.sticky || $claim == WriterProof.wireBytes ||
          $claim == V2.History.Genuine.write || $claim == V2.History.Delivers.append ||
          $claim == V2.History.Delivers.complete || $claim == StreamProof.tag ||
          $claim == V2.StreamSource.resizeBatch ||
          $claim == V2.Withdrawal.after || $claim == V2.Withdrawal.hidden || $claim == V2.Withdrawal.other ||
          $claim == V2.Withdrawal.rejectedCapture || $claim == Sizing.dropOwner ||
          $claim == V2.AttachmentEnd.oneWinner || $claim == V2.AttachmentEnd.automaticGrace ||
          $claim == V2.AttachmentEnd.grace || $claim == V2.AttachmentEnd.alreadyRemoved ||
          $claim == V2.AttachmentEnd.rejoin ||
          $claim == V2.Client.Termination.winner || $claim == V2.Client.Termination.once ||
          $claim == V2.Client.KeyScan.noPending || $claim == V2.Client.KeyShape.signatures ||
          $claim == V2.Client.KeyPrefix.firstWait ||
          $claim == V2.Client.Pump.finished || $claim == V2.Client.Greeting.accepts || $claim == V2.Client.Greeting.notChecked ||
          $claim == V2.Client.CliLink.restart || $claim == V2.Client.CliLink.again ||
          $claim == V2.Client.CliLink.phases || $claim == V2.Client.CliLink.ceiling || $claim == V2.Client.Settlement.missing ||
          $claim == V2.Client.Arrival.dropped || $claim == V2.Client.Arrival.localLoss || $claim == ArrivalProof.eventFields ||
          $claim == V2.Client.CloseOffer.attempted || $claim == V2.Client.Outbox.canceled || $claim == V2.Client.Outgoing.available ||
          $claim == V2.Client.Handshake.restart || $claim == V2.Client.Handshake.eligible ||
          $claim == Handshake.projection || $claim == Handshake.updated ||
          $claim == Screen.requested ||
          $claim == V2.Client.stopped || $claim == V2.Client.terminalTail ||
          $claim == V2.Queries.complete || $claim == V2.Queries.separate ||
          $claim == V2.Size.complete || $claim == V2.Size.noResize || $claim == V2.Size.coalesce ||
          $claim == V2.SnapshotCapture.waitsOnly || $claim == V2.SnapshotCapture.lastObservation ||
          $claim == V2.SnapshotCapture.timeout || $claim == V2.SnapshotCapture.parkSuccess ||
          $claim == V2.SnapshotCapture.parkImage || $claim == V2.SnapshotCapture.retryExample ||
          $claim == SnapshotCapture.discard ||
          $claim == V2.SnapshotTransfer.During.conserves || $claim == SnapshotTransferProof.wireBytes ||
          $claim == V2.Queries.override || $claim == V2.Queries.reset ||
          $claim == V2.Queries.independent || $claim == V2.Queries.unchanged ||
          $claim == V2.Program.Clock.filter || $claim == V2.Program.Clock.clean ||
          $claim == V2.Program.segment || $claim == V2.Program.survivors ||
          $claim == V2.Publication.catalog || $claim == V2.Publication.kindIndex ||
          $claim == V2.Publication.exitThenRemoval || $claim == Publication.variant || $claim == Publication.discriminator ||
          $claim == V2.Publication.classified || $claim == V2.Publication.ordered ||
          $claim == V2.Publication.registrationOrder || $claim == V2.Publication.lateClose ||
          $claim == V2.Publication.pieceBounds ||
          $claim == V2.Refresh.boundary || $claim == V2.Refresh.numbered ||
          $claim == V2.Refresh.listCut || $claim == Refresh.eventFields ||
          $claim == V2.StreamExample.skipped || $claim == V2.Journal.restart ||
          $claim == V2.Journal.once || $claim == V2.Journal.boundaries || $claim == V2.Input.total ||
          $claim == NativeReceive.writeback || $claim == NativeReceive.raw ||
          $claim == V2.Client.playable ||
          $claim == ClientReply.fields || $claim == V2.Client.stable ||
          $claim == V2.Client.retained || $claim == InboxProof.replyFields || $claim == InputProof.overflow || $claim == InputProof.notRunning ||
          $claim == InputProof.stateFields || $claim == InputProof.unitFields || $claim == InputProof.distinctCallbacks ]]; then
      axioms="propext"
    elif [[ $claim == SummaryDrain.numbered || $claim == SummaryDrain.positions ||
          $claim == SummaryDrain.change || $claim == Pages.Visit.sameHandles ||
          $claim == ExitChoice.valid || $claim == V2.Summary.Example.laterEdit ||
          $claim == SummaryQueue.fifoLabels || $claim == SummaryQueue.reading || $claim == SummaryQueue.selectedKey ||
          $claim == V2.Admission.precheck || $claim == V2.Admission.rejected ||
          $claim == V2.Admission.request || $claim == V2.Admission.automatic ||
          $claim == V2.Admission.expiry || $claim == V2.Admission.grace ||
          $claim == V2.Admission.overlap || $claim == V2.Admission.laterToken ||
          $claim == V2.Admission.drained || $claim == V2.Admission.pending ||
          $claim == V2.Admission.afterWait || $claim == V2.Admission.transferred ||
          $claim == V2.Shutdown.fullBarrier || $claim == V2.Shutdown.unlocked ||
          $claim == ExitAdmission.blocked || $claim == AttachmentEnd.expiryTicket ||
          $claim == V2.Utf8.translation || $claim == Utf8Width.invalid || $claim == Utf8Width.source ||
          $claim == Utf8Width.fetched ||
          $claim == Carrier.unixPeer || $claim == Carrier.localBind || $claim == Carrier.upgrade ||
          $claim == Carrier.certFiles || $claim == Carrier.outbound || $claim == Carrier.transport ||
          $claim == V2.Refresh.reset || $claim == V2.Refresh.caughtUp || $claim == V2.Refresh.rescan ||
          $claim == V2.Client.Termination.attempted || $claim == TerminateProof.count || $claim == TerminateProof.tableFields ||
          $claim == CliLinkProof.retry || $claim == V2.Client.Settlement.parsed ||
          $claim == ArrivalProof.limit || $claim == WeakProof.accepted || $claim == V2.Client.Outbox.pressure || $claim == Outgoing.observation ||
          $claim == V2.Client.Scoped.replaced || $claim == V2.Client.WebMount.keeps ||
          $claim == V2.Client.Screen.early || $claim == V2.Client.Screen.split ||
          $claim == V2.Client.Screen.signal ||
          $claim == V2.Refresh.interrupted || $claim == V2.Refresh.appliedPrefix || $claim == V2.Refresh.afterDelay ||
          $claim == SendProof.bytesExact || $claim == SendProof.parse_length ||
          $claim == SendProof.requestedFields || $claim == SendProof.resultFields ||
          $claim == V2.Serve.urgent || $claim == WriterServeProof.bootstrap || $claim == OpenProof.attached || $claim == V2.Activation.fabricated || $claim == V2.Opening.future ||
          $claim == V2.Dispatch.listedSource || $claim == V2.Dispatch.unlistedFailure ||
          $claim == V2.Channels.reopen || $claim == Operation.rejected ||
          $claim == V2.Opening.Registry.distinct || $claim == V2.Opening.Registry.live || $claim == V2.Opening.Registry.unique ||
          $claim == V2.Read.logicalLinesSelected || $claim == ReadDispatch.format || $claim == ReadIndex.injective ||
          $claim == V2.Command.Observed.missedRetained ||
          $claim == V2.Read.longestSuffix || $claim == Read.formatOf || $claim == V2.exitIsFinal || $claim == V2.run_append ||
          $claim == V2.Signals.noSuccess || $claim == V2.Signals.selected ||
          $claim == ChildProof.display || $claim == ChildProof.cleared ||
          $claim == V2.Recovery.completePair || $claim == V2.Recovery.neededLookup ||
          $claim == ShutdownGateProof.observed || $claim == ShutdownGateProof.tracking ||
          $claim == Recovery.absence || $claim == V2.Restart.renamed || $claim == V2.Restore.loadedChanges ||
          $claim == Restore.normalized ||
          $claim == V2.Parking.everyFiveMinutes || $claim == V2.Parking.writesOnlyReady ||
          $claim == Parking.interval || $claim == Parking.admission || $claim == V2.Persist.ordered ||
          $claim == V2.Persist.beforeRename || $claim == V2.Persist.preservesSelected ||
          $claim == V2.Persist.generationCrash || $claim == V2.Persist.metadataCrash ||
          $claim == V2.Persist.noRollbackAfterSuccess || $claim == V2.Persist.retainOnFailure ||
          $claim == V2.SaveCut.sameCut || $claim == SaveCapture.rawBytes ||
          $claim == V2.SaveCut.stable || $claim == V2.SaveCut.replace || $claim == V2.SaveCut.staleAfterEdit ||
          $claim == IdentityProof.boot || $claim == IdentityProof.issued || $claim == IdentityProof.terminal ||
          $claim == V2.Launch.commandValid || $claim == V2.Shutdown.admittedLaunches ||
          $claim == V2.Shutdown.blockedLaunch || $claim == V2.Shutdown.blockedWatch ||
          $claim == V2.Shutdown.barriers || $claim == V2.Shutdown.failedJoins ||
          $claim == V2.Shutdown.attempted || $claim == ShutdownCheck.cancelled ||
          $claim == ShutdownCheck.draining || $claim == ShutdownCheck.present ||
          $claim == V2.Client.retry || $claim == V2.Inbox.full || $claim == V2.Inbox.over || $claim == V2.Inbox.bounded ||
          $claim == V2.OutputLog.deadline || $claim == V2.OutputLog.prefixLength ||
          $claim == V2.Lifecycle.pending || $claim == V2.Log.noAdvance || $claim == Rendezvous.readFrame ||
          $claim == V2.offsetRoundTrip || $claim == V2.offsetInverse || $claim == V2.shortOutput ||
          $claim == V2.wordRoundTrip || $claim == V2.bytesRoundTrip || $claim == seqPredicate ||
          $claim == V2.Writer.trip || $claim == V2.Writer.Run.conservation ||
          $claim == V2.Writer.Run.prefix || $claim == V2.Writer.Run.canWrite ||
          $claim == V2.Writer.Traffic.accounted || $claim == V2.Writer.Traffic.noReopen ||
          $claim == WriterProof.closed || $claim == WriterProof.last ||
          $claim == WriterProof.interleaveLast ||
          $claim == V2.FirstBad.same || $claim == V2.FirstBad.valid ||
          $claim == V2.Instances.append || $claim == V2.Instances.segment || $claim == V2.Instances.sealed ||
          $claim == V2.Instances.reuse || $claim == V2.Instances.typed || $claim == V2.Instances.interrupted ||
          $claim == V2.History.Genuine.mark || $claim == V2.History.Delivers.write ||
          $claim == V2.History.Delivers.mark || $claim == V2.History.Delivers.agree ||
          $claim == V2.AttachmentEnd.selected || $claim == V2.AttachmentEnd.immediate ||
          $claim == V2.AttachmentEnd.explicitGrace || $claim == V2.AttachmentEnd.terminal ||
          $claim == AttachmentEnd.elapsed || $claim == AttachmentEnd.closeRequest ||
          $claim == V2.StreamSource.run_append || $claim == V2.StreamSource.sealed ||
          $claim == V2.StreamSource.initial || $claim == V2.StreamSource.preserve ||
          $claim == V2.StreamSource.valid || $claim == V2.StreamSource.streamBytes ||
          $claim == V2.StreamSource.markerBound || $claim == StreamSourceProof.legal ||
          $claim == V2.SnapshotCapture.exactCut || $claim == SnapshotCapture.reset || $claim == SnapshotCapture.empty ||
          $claim == V2.SnapshotTransfer.Started.frontier || $claim == V2.SnapshotTransfer.InFlight.interrupt ||
          $claim == V2.Payload.describeSubset || $claim == V2.StreamExample.reconnect || $claim == V2.Client.charged ||
          $claim == V2.StreamExample.due || $claim == StreamProof.bytes_preserved ||
          $claim == StreamProof.genuine || $claim == StreamProof.observe ||
          $claim == V2.Withdrawal.pendingWrite || $claim == V2.Withdrawal.suppress || $claim == Withdrawal.winner || $claim == Sizing.ownerEq ||
          $claim == V2.Size.noReports || $claim == Sizing.consume ||
          $claim == V2.Wait.grows || $claim == Wait.Active.shifted ||
          $claim == Wait.lifting || $claim == Wait.liftingMax || $claim == Wait.liftingMin ||
          $claim == V2.Wait.eviction || $claim == V2.Wait.keepsReach || $claim == Wait.byteValue ||
          $claim == Wait.runPredicate || $claim == Wait.retainPredicate ||
          $claim == V2.Pages.longest || $claim == V2.Pages.bounds ||
          $claim == V2.Pages.progress || $claim == V2.Pages.firstException ||
          $claim == Observed.validEvents ||
          $claim == V2.Publication.cleanupReasons || $claim == V2.Publication.restoreReasons ||
          $claim == V2.Publication.afterRemoval || $claim == V2.Publication.bells ||
          $claim == V2.Publication.complete ||
          $claim == V2.Program.Clock.store || $claim == V2.Program.loadClock ||
          $claim == V2.Program.reportSorted || $claim == V2.Program.restoredLimit || $claim == ProgramProof.discarded ||
          $claim == Journal.nextNumbers || $claim == V2.Journal.longest ||
          $claim == V2.Journal.continuous || $claim == V2.Journal.replayBeforeLive ||
          $claim == V2.RestoreBudget.unchanged ||
          $claim == Offer.endpoints ||
          $claim == V2.Client.Scoped.join || $claim == V2.Client.Scoped.unchanged || $claim == BatchWire.ready ||
          $claim == NativeBatch.roomFor ||
          $claim == SnapshotStepProof.readyStore || $claim == V2.Client.SnapshotStep.images ||
          $claim == V2.Client.SnapshotStep.retained || $claim == V2.Client.SnapshotStep.retainedHeader ||
          $claim == V2.Client.Outer.filteredSize ||
          $claim == V2.Queries.floorHigh || $claim == V2.Client.Outer.once || $claim == V2.Client.Outer.delayed ||
          $claim == V2.Input.bound || $claim == WriteProof.receiptFields ]]; then
      axioms="propext, Quot.sound"
    fi
    echo "'$claim' depends on axioms: [$axioms]" >> "$file.expected"
  done
  lean -DwarningAsError=true -o "$file.olean" "$file.lean" | tee "$file.audit"
  diff -u "$file.expected" "$file.audit"
}
for dep in schemars serde serde_json; do
  externs+=(--extern "$dep=$(metadata "$dep")")
done
mkdir OptimizedWire
cp "$skill"/OptimizedWire/FunsExternal.lean OptimizedWire/
cp "$skill"/Lookup.lean .
extract OptimizedWire \
  --start-from crate::frame::_::from_u8 --mir optimized --rustc-arg=-Zinline-mir=yes \
  --rustc-arg=-Zinline-mir-hint-threshold=4 --include core::iter::adapters::copied::Copied \
  --exclude core::slice::iter::_::find --include core::iter::adapters::copied::_::next -- \
  --crate-type lib --crate-name proto --edition 2024 "${args[@]}" "${externs[@]}" proto/lib.rs
translate OptimizedWire Types FunsExternal Funs
audit Lookup Lookup.discriminant Lookup.allKinds Lookup.lookupByte

mkdir Wire
cp "$skill"/Wire/{TypesExternal,Tags,FunsExternal}.lean Wire/
cp "$skill"/{Protocol,Decoder,Constants,Output,Decode}.lean .
extract Wire \
  --start-from '{impl core::default::Default for crate::limits::Limits}::default' \
  --start-from crate::VERSION --start-from crate::message::TAIL_MAX_BYTES \
  --start-from crate::frame::encode_header --start-from crate::frame::FrameType::ALL \
  --start-from crate::frame::parse_frame --start-from crate::frame::parse_output \
  --start-from '{impl core::default::Default for crate::frame::FrameDecoder}::default' \
  --start-from crate::frame::encode_output \
  --start-from crate::frame::_::push --start-from crate::frame::_::next_frame \
  --start-from crate::frame::_::is_server --start-from crate::frame::_::allowed_on \
  --start-from crate::frame::_::is_json --opaque crate::frame::_::from_u8 --include core::option::_::branch -- \
  --crate-type lib --crate-name proto --edition 2024 "${args[@]}" "${externs[@]}" proto/lib.rs
translate Wire TypesExternal Types Tags FunsExternal Funs

translate Model TypesExternal Types

mkdir Log
cp "$skill"/Log/{TypesExternal,FunsExternal}.lean Log/
cp "$skill"/{Follow,LogRefinement,Record}.lean .
extract Log \
  --start-from crate::read::record --opaque crate::log::completion --opaque crate::log::internal \
  --opaque crate::log::_::join --opaque crate::read::_::new --opaque crate::read::_::run \
  --start-from crate::read::_::follow --opaque crate::follow::_::has_changed --opaque crate::follow::_::borrow \
  --include core::option::_::clone \
  --start-from crate::progress --start-from crate::guard --opaque crate::open \
  --opaque crate::internal --opaque crate::base64::engine::general_purpose::_::encode \
  --include core::option::_::is_some_and --include core::option::_::map_or \
  --include proto::limits::cap --include proto::message::TAIL_MAX_BYTES --include proto::message::_::clone -- \
  --crate-name logcheck --crate-type lib --edition 2024 --extern "proto=$proto" "${args[@]}" follow.rs
translate Log TypesExternal Types

mkdir SnapshotTransfer
cp "$skill"/SnapshotTransfer/{TypesExternal,FunsExternal}.lean SnapshotTransfer/
cp "$skill/SnapshotTransferProof.lean" .
python3 "$skill/SnapshotTransfer.py"
python3 "$skill/WriterServe.py"
extract SnapshotTransfer \
  --start-from crate::boundary --opaque crate::snapshot::ready_end --start-from crate::advertise --start-from crate::_::delay \
  --include core::option::_::branch --include core::bool::_::then_some \
  --start-from crate::_::before_pull --start-from crate::_::after_pull --start-from crate::_::gap_frame \
  --start-from crate::_::received --start-from crate::boot_result --start-from crate::before_chunk \
  --start-from crate::_::begin --start-from crate::_::send_snapshot_chunk \
  --start-from crate::_::charge --start-from crate::_::priority \
  --opaque crate::_::note_finished --include core::option::_::is_some_and -- \
  --crate-type lib --edition 2024 -A dead_code --extern "proto=$proto" "${args[@]}" transfer.rs
translate SnapshotTransfer TypesExternal Types

mkdir Life
cp "$skill"/Life/*External.lean Life/
cp "$skill"/Life.lean .
python3 -B "$skill/lifecycle.py"
extract Life \
  --start-from crate::ended --start-from crate::remove_now --opaque crate::Trace --opaque crate::_::emit \
  --start-from crate::_::get --start-from crate::register --start-from crate::register_command \
  --start-from crate::keep_log --opaque crate::tempfile --opaque crate::_::clone --include core::option::_::clone \
  --start-from crate::_::end --opaque crate::Stream --opaque crate::_::add_marker \
  --opaque crate::_::flush_effects --opaque crate::_::drop_transient_records --opaque crate::_::to_proto \
  --opaque crate::announced --opaque crate::_::notify_waiters --opaque crate::_::notify_one \
  --include proto::message::_::clone --start-from crate::_::status --start-from crate::_::gone --start-from crate::_::running \
  --start-from crate::_::terminal --start-from crate::retire --start-from crate::stop_command \
  --start-from crate::observe --opaque crate::watch::_::borrow \
  --opaque crate::watch::_::clone --opaque crate::_::cancel \
  --include core::option::_::is_some_and --include core::option::_::branch \
  --include core::option::_::cloned --include core::option::_::and_then --include core::option::_::filter --include proto::message::_::eq -- \
  --crate-name lifecycle --crate-type lib --edition 2024 --extern "proto=$proto" "${args[@]}" lifecycle.rs
translate Life TypesExternal Types

mkdir FrameLayout Held
cp "$skill"/Held/{TypesExternal,FunsExternal}.lean Held/
cp "$skill"/Bootstrap.lean .
client=(--crate-type lib --edition 2024 -A dead_code --extern "proto=$proto" "${args[@]}" client.rs)
extract FrameLayout --start-from crate::width --consts values -- "${client[@]}"
translate FrameLayout Types Funs
extract Held \
  --start-from crate::_::handle --include proto::frame::_::eq --include core::hint::must_use \
  --include core::option::_::as_ref --opaque proto::message::Resume --opaque proto::message::Exit -- "${client[@]}"
translate Held TypesExternal Types

mkdir Marker
cp "$skill"/Marker/{TypesExternal,FunsExternal}.lean Marker/
cp "$skill"/MarkerFile.lean .
python3 "$skill/marker.py"
extract Marker --start-from crate::completion --start-from crate::publish --start-from crate::create \
  --opaque crate::env --include libc --include core::io::error::_::eq -- \
  --crate-name marker --crate-type lib --edition 2024 \
  --extern "proto=$proto" --extern "libc=$(metadata libc tokio)" "${args[@]}" marker.rs
translate Marker TypesExternal Types

mkdir Drain
cp "$skill"/Drain/{TypesExternal,FunsExternal}.lean Drain/
cp "$skill"/{Drain,OutputLog,StreamSourceProof}.lean .
python3 -B "$skill/output.py"
extract Drain --start-from crate::managed --start-from crate::created --include proto::message::_::clone \
  --opaque crate::env --include libc --include core::io::error::_::eq --include core::option::_::eq -- \
  --crate-name drain --crate-type lib --edition 2024 --extern "proto=$proto" --extern "libc=$(metadata libc tokio)" "${args[@]}" drain.rs
translate Drain TypesExternal Types

mkdir Status
cp "$skill"/Status/{TypesExternal,FunsExternal}.lean Status/
cp "$skill"/{ProgramProof,AckProof,RemovalProof,ReportProof,AttentionProof}.lean .
extract Status \
  --start-from crate::initial --include proto::limits::cap \
  --include core::option::_::and_then \
  --start-from crate::_::resolved --start-from crate::_::attention --start-from crate::_::all \
  --start-from crate::_::apply_status_report --start-from crate::_::prompt_cleanup --start-from crate::_::exit_cleanup \
  --opaque crate::slash --opaque crate::slashes --opaque crate::starts \
  --include proto::message::_::eq --include proto::message::_::ACKABLE --include proto::message::_::can_ack \
  --include core::option::_::branch --include core::bool::_::then_some \
  --include core::option::_::clone \
  --start-from crate::edit --start-from crate::_::restored --start-from crate::_::tick \
  --opaque crate::_::announce --include core::option::_::unwrap_or_default \
  --include core::option::_::is_none_or --include proto::message::_::clone -- \
  --crate-name statuscheck --crate-type lib --edition 2024 -A dead_code --extern "proto=$proto" "${args[@]}" status.rs
translate Status TypesExternal Types FunsExternal Funs

compile Model FunsExternal Funs

cp "$skill"/verify-{driver,wait}.rs .
wait_args=()
for dep in proto memchr tokio regex; do
  build=build
  if [[ $dep == tokio || $dep == regex ]]; then build=$dep; fi
  path=$(metadata "$dep" "$build")
  wait_args+=(--extern "$dep=$path" --extern "$dep=${path%.rmeta}.rlib")
done
rustc --edition 2024 --cfg verify_wait -Dwarnings -A dead_code "${args[@]}" "${wait_args[@]}" verify-driver.rs -o verify-wait
./verify-wait

lean -DwarningAsError=true -o Proof.olean Proof.lean
lean -DwarningAsError=true -o Frames.olean Frames.lean
lean -DwarningAsError=true -o Batch.olean Batch.lean
audit Native initGood addMarkers addGood historyGood appendMarkers retained \
  historyBytes byteCursors byteWitness resizeWitness capacityWitness ringSplit readSlices readWitness \
  markerOrder seqPredicate markerCap capV2 seqAt markersAfter cursorWitness \
  historyMarkers latestSequence replayMarkers replayComplete replayWitness missingByteWitness \
  frameLimits iteratorView iteratorTake peekOffset exitCopies exitRecordCopies drainMarkers pullOutput frameStep \
  FrameExample.linkedSteps FrameExample.exitStep \
  batchUnique replayBatch FrameExample.batchWitness \
  constructSuccess appendSuccess markerSuccess ownedRead byteBefore copyWitness pageWitness \
  Native.checkMarker Native.output Native.outputDesync Native.resized Native.resizedDesync \
  Native.exited Native.exitedDesync Native.consecutive Native.consume Native.acceptsBatch \
  Native.Example.replay Native.Example.overflow

audit Reconnect Reconnect.liveCursor Reconnect.openGate Reconnect.openWitness Reconnect.growth \
  Reconnect.endReady Reconnect.decisions Reconnect.afterWrites Reconnect.tiedGap

audit Finality V2.run_append V2.exitIsFinal V2.validStream_of_exitIsFinal \
  retainedTurn Finality.turnFinality Finality.stoppedAtExit Finality.batchFinality \
  Finality.admitted Finality.noGap Finality.replayFinality Finality.exitIsFinal \
  Finality.Example.replayWitness Finality.Example.resumeWitness Finality.Example.afterGap Finality.Example.overdue

audit StreamProof V2.History.Genuine.write V2.History.Genuine.mark V2.track_append \
  V2.History.Delivers.append V2.History.Delivers.complete V2.History.Delivers.agree \
  V2.History.Delivers.interrupt V2.History.Delivers.write V2.History.Delivers.mark \
  V2.History.Serves.all V2.StreamExample.reconnect V2.StreamExample.due V2.StreamExample.skipped \
  StreamProof.bytes_preserved StreamProof.markers_preserved StreamProof.tag \
  StreamProof.genuine StreamProof.storage StreamProof.cut StreamProof.select \
  StreamProof.observe StreamProof.batch StreamProof.enabled StreamProof.Segment.prepend \
  StreamProof.segment StreamProof.replay StreamProof.extend \
  StreamProof.Example.reconnect StreamProof.Example.growing

audit Backedge Backedge.{unroll,runs,exactRun,fresh,replay,fromStart,serves,badCap,exactFailure,failureFromStart}

lean -DwarningAsError=true -o Wait.olean Wait.lean
lean -DwarningAsError=true -o Filter.olean Filter.lean
lean -DwarningAsError=true -o Push.olean Push.lean
lean -DwarningAsError=true -o Trim.olean Trim.lean
audit Literal Wait.runPredicate Wait.rawOffset Wait.resolveOffsets Wait.resolveLive \
  Wait.Example.beforeEscape Wait.Example.afterLast \
  Wait.vtFeed Wait.prefixLength Wait.waitPredicate Wait.filteredAppend Wait.extendWriter \
  Wait.pushTurn Wait.pushText Wait.emptyWriter Wait.combinePush Wait.Example.splitColor \
  Wait.retainPredicate Wait.dropFront Wait.trimWriter Wait.limit Wait.belowLimit Wait.trimText \
  Wait.contiguous Wait.afterGap Wait.Example.gapExample Wait.Example.singleRun \
  Wait.firstSome Wait.findText Wait.firstOverlap Wait.scanLiteral Wait.beginSearch Wait.missTrim \
  Wait.literalStep Wait.Example.splitLiteral

audit Search V2.Wait.noOverlap V2.Wait.splitProjection V2.Wait.restart V2.Wait.earliest \
  V2.Wait.inReach V2.Wait.keepsReach V2.Wait.splitColor \
  Wait.byteValue Wait.phaseStep Wait.projects Wait.unscanned Wait.noOutput Wait.noLive \
  Wait.findRegex Wait.startSearch Wait.extend Wait.compact Wait.regexStep Wait.locate \
  Wait.firstLiteral Wait.trackInitial Wait.continueLiteral Wait.searchLiteral Wait.readReady \
  Wait.liveRegex Wait.liveLiteral Wait.Example.regexWitness

echo 'import V2.Colors' > ColorRules.lean
audit ColorRules V2.Queries.{reported,override,reset,independent,profileDefaults}
echo 'import V2.WebMount' > WebRules.lean
audit WebRules V2.Client.WebMount.{sends,independent,markers,sameDefaults,Observed.missing,keeps,before}

cp "$skill/Rows.lean" .
audit Rows V2.Read.defaults V2.Read.scrollbackOnly Read.formatOf Read.select

audit Tail Tail.fresh Tail.plainPredicate Tail.plain Tail.window Tail.Example.beforeQuote

audit Viewport Viewport.smallest Viewport.chooseSize Viewport.Example.reports
audit Size V2.Size.complete V2.Size.smallest_iff V2.Size.noReports V2.Size.ownerAfterReport V2.Size.ownerAfterClose \
  V2.Size.noResize V2.Size.coalesce V2.Size.reuseTimer V2.Size.oneWake V2.Size.afterClose V2.Size.twoMarkers \
  Sizing.eqID Sizing.ownerEq Sizing.dropOwner \
  Sizing.checkSize Sizing.checkResize Sizing.explicitSize Sizing.recordViewport Sizing.coalesced \
  Sizing.consume Sizing.recorded Sizing.submitted Sizing.delayed Sizing.selection Sizing.setPolicy Sizing.close Sizing.applyReport Sizing.parked Sizing.exited
cp "$skill/ActiveSize.lean" .
audit ActiveSize V2.Size.{follow,blocked,immediate,ordinary,drag,handoff} ActiveSize.reportAction
audit Resize Resize.cellValue Resize.resizeTo Resize.noProcess Resize.marker Resize.reportMarker Resize.closeWake Resize.Example.afterClose

mkdir ResizeOrder
cp "$skill"/ResizeOrder/{TypesExternal,FunsExternal}.lean ResizeOrder/
cp "$skill"/ResizeControl.lean .
extract ResizeOrder \
  --start-from crate::route --start-from crate::tick --start-from crate::arm \
  --opaque proto::message::ViewportIntent --opaque proto::message::SizePolicy --opaque proto::message::Profile \
  --mir optimized --rustc-arg=-Zinline-mir=yes --rustc-arg=-Zinline-mir-hint-threshold=60 -- \
  --crate-type lib --edition 2024 -A dead_code --extern "proto=$proto" "${args[@]}" resize_order.rs
translate ResizeOrder TypesExternal Types FunsExternal Funs
audit ResizeControl ResizeControl.order ResizeControl.policyThenAxes ResizeControl.Example.twoRequests \
  V2.Size.late ResizeControl.arm ResizeControl.tick ResizeControl.idle

audit Journal Journal.evict Journal.nextLeast Journal.nextNumbers Journal.initial Journal.emit \
  Journal.retainedSuffix Journal.exactFiltering Journal.cursor Journal.diagnostic Journal.subscribe Journal.Example.replay
audit Subscription V2.Journal.longest V2.Journal.emptySuffix V2.Journal.continuous \
  V2.Journal.replayBeforeLive V2.Journal.restart V2.Journal.once V2.Journal.boundaries \
  Journal.history Journal.refinesCut Journal.replayCalls Journal.selection Journal.dispatch \
  Journal.Example.replayOrStop

mkdir WriterModel
cp "$skill/WriterModel/FunsExternal.lean" WriterModel/
cp "$skill"/{WriterProof,TrafficProof,TrafficExample,JournalJoin}.lean .
python3 "$skill/Writer.py"
extract WriterModel \
  --start-from crate::init --include proto::limits::cap \
  --start-from crate::_::send --start-from crate::_::send_last --start-from crate::_::is_closed \
  --start-from crate::_::over_high_water --start-from crate::_::recheck \
  --start-from crate::write_queued --start-from crate::disconnect -- \
  --crate-type lib --edition 2024 -A dead_code --extern "proto=$proto" "${args[@]}" writer.rs
translate WriterModel Types FunsExternal Funs
audit WriterProof V2.Writer.overflow_iff V2.Writer.trip V2.Writer.wake_iff \
  V2.Writer.Run.conservation V2.Writer.Run.prefix V2.Writer.Run.canWrite V2.Writer.interrupted \
  WriterProof.wireBytes WriterProof.initial WriterProof.watermark WriterProof.pause WriterProof.recheck WriterProof.closed \
  WriterProof.offer WriterProof.last WriterProof.exhausted WriterProof.write WriterProof.shutdown \
  WriterProof.service WriterProof.transfer
audit TrafficProof V2.Writer.Traffic.append V2.Writer.Traffic.map V2.Writer.Traffic.run \
  V2.Writer.Traffic.fifo V2.Writer.Traffic.accounted V2.Writer.Run.terminal \
  V2.Writer.Queue.sticky V2.Writer.Traffic.noReopen WriterProof.record WriterProof.encoded \
  WriterProof.resolved WriterProof.interleave WriterProof.interleaveLast WriterProof.drainHead
audit TrafficExample WriterProof.overflowAccepted WriterProof.repeated
audit JournalJoin WriterProof.replayRefusal

cp "$skill/Iterators.lean" .
for file in Iterators PagesView PagesCopies PagesObservation PagesLoop Pages PagesDispatch; do
  lean -DwarningAsError=true -o "$file.olean" "$file.lean"
done
audit PagesExample V2.fitting_le V2.truncate_le V2.maximal \
  V2.Pages.membership V2.Pages.ascending V2.Pages.longest V2.Pages.bounds \
  V2.Pages.progress V2.Pages.resume V2.Pages.restrict V2.Pages.remaining V2.Pages.advance \
  V2.Pages.joinedCharge V2.Pages.envelope V2.Pages.frame V2.Pages.firstException \
  V2.Pages.escapedArguments V2.Pages.defaultItem V2.Pages.defaultPage \
  Pages.projection Pages.Example.inspectedFields \
  Pages.sessionCopy Pages.recordCopy Pages.attentionCopy Pages.deref Pages.truncate \
  Pages.attach Pages.attachments Pages.history Pages.cursor Pages.session \
  Pages.Example.parkedReply Pages.encode Pages.loopPage Pages.terminalView Pages.candidates Pages.pageOf \
  Pages.list Pages.subscribe Pages.get Pages.inspect Pages.label Pages.defaultList \
  V2.Payload.pageSubscription V2.Payload.cursorSubscription V2.Pages.listPayload V2.Pages.subscriptionPayload \
  Pages.defaultSubscribe Pages.Example.defaultReplies Pages.Example.pageCut Pages.Example.edit

audit Publication V2.Publication.kindIndex V2.Publication.catalog V2.Publication.uniqueNames \
  V2.Publication.exitThenRemoval Publication.variant Publication.coverage \
  V2.Publication.classified V2.Publication.ordered V2.Publication.registrationOrder \
  V2.Publication.afterRemoval V2.Publication.attentionChanged V2.Publication.lateClose \
  V2.Publication.bells Publication.lookup Publication.discriminator Publication.envelope \
  Publication.fanOut Publication.commit Publication.suppress Publication.subscribeLive \
  Publication.Example.firstLive Publication.Example.refusedReplay
audit PublicationSources Publication.emitAll Publication.emitSession Publication.created Publication.ended \
  Publication.critical Publication.withdraw Publication.finish Publication.changed Publication.finished \
  Publication.Example.closeBatch \
  Publication.opening Publication.closing Publication.announceStart Publication.fields Publication.announcement

mkdir Order
cp "$skill"/Order/{TypesExternal,FunsExternal}.lean Order/
python3 -B "$skill/order.py"
extract Order --start-from crate::_::new --start-from crate::_::publish_summary \
  --start-from crate::_::insert_entry --start-from crate::_::retire \
  --opaque proto::message::Session --opaque proto::message::_::clone --opaque crate::key \
  --opaque crate::Map --opaque crate::_::get_mut --opaque crate::_::insert --opaque crate::_::remove -- \
  --crate-type lib --edition 2024 -A dead_code -Dwarnings --extern "proto=$proto" "${args[@]}" order.rs
translate Order TypesExternal Types FunsExternal Funs

mkdir Visit
cp "$skill"/Visit/{TypesExternal,FunsExternal}.lean Visit/
extract Visit --start-from crate::visit \
  --opaque crate::Slot --opaque crate::Terminals --opaque crate::Capture --opaque crate::Codec \
  --opaque crate::_::lock --opaque crate::_::observe --opaque crate::_::to_proto \
  --opaque crate::serde_json::to_writer --opaque proto::message::Session -- \
  --crate-name visit --crate-type lib --edition 2024 -A dead_code --extern "proto=$proto" "${args[@]}" visit.rs
translate Visit TypesExternal Types FunsExternal Funs
lean -DwarningAsError=true -o PagesVisit.olean PagesVisit.lean
audit PagesVisitExample Pages.selection Pages.Visit.slotMut Pages.Visit.observe Pages.Visit.absent \
  Pages.Visit.step Pages.Visit.agree Pages.Visit.written Pages.Visit.range Pages.Visit.sameHandles \
  Pages.Visit.page Pages.Visit.lookup Pages.Visit.returned Pages.Visit.Example.ready \
  Pages.Visit.Example.writeback Pages.Visit.Example.sampled Pages.Visit.Example.level

mkdir SummaryDrain
cp "$skill"/SummaryDrain/{TypesExternal,FunsExternal}.lean SummaryDrain/
cp "$skill/SummaryDrainProof.lean" .
python3 "$skill/SummaryDrain.py"
extract SummaryDrain --start-from crate::_::changes --start-from crate::_::drain --start-from crate::_::change \
  --start-from crate::_::publish --start-from crate::_::publish_with --start-from crate::edit --start-from crate::claim \
  --opaque proto::message::Session --opaque proto::message::Peer --opaque proto::message::StatusRecord \
  --opaque proto::message::StatusReason --opaque proto::message::ProgressState \
  --include core::option::_::map --include core::option::_::cloned -- \
  --crate-type lib --edition 2024 -A dead_code --extern "proto=$proto" "${args[@]}" summary_drain.rs
translate SummaryDrain TypesExternal Types FunsExternal Funs
audit SummaryDrainProof SummaryDrain.{eventBijective,numbered,positions,order,capture,publishWith,publish,change,changes,label,successive,offer,claim,unchanged} \
  SummaryDrain.Example.{renamed,exited,quiet,exhausted}

audit PublicationEffects V2.Publication.notification V2.Publication.bellWindow \
  V2.Publication.reportBeforeAnnouncement Publication.callbacks Publication.coalesce \
  Publication.effectStep Publication.progressLimit Publication.flush
audit PublicationOffsets V2.Publication.complete V2.Publication.pieceBounds V2.Publication.splitST \
  V2.Publication.otherByte Publication.Offsets.resumed Publication.Offsets.held
audit PublicationPieces Publication.Offsets.cut Publication.Offsets.boundaries Publication.Offsets.write

audit Constants V2.Limits.outputRoom V2.Limits.controlFits V2.Limits.frameFits32 \
  Limits.defaults Limits.version Limits.header Limits.offset Limits.tail

lean -DwarningAsError=true -o Protocol.olean Protocol.lean
audit Decoder V2.FrameKind.listed V2.FrameKind.uniqueNames V2.FrameKind.serverBit V2.decodeTag_iff \
  V2.headerWidths V2.headerLength V2.shortHeader V2.flagsIgnored V2.wordRoundTrip V2.bytesRoundTrip V2.headerRoundTrip V2.frameRoundTrip \
  kindFrameType frameTypeKind discriminant lookupTag joinedLookup listedKinds \
  writeWord readWord headerMeaning encodeHeaderV2 parseHeaderV2 parseFrameV2 \
  BitVec.toLEBytes_getElem_testBit BitVec.fromLEBytes_getElem listedTags protocolTags \
  frameDirection frameChannel frameEncoding encodeHeader parseHeader headerRoundTrip parseFrame parseOutput \
  outputExample missingOffset pushBytes needHeader headerError nextBody splitFrame decoderExample
audit Output V2.offsetLength V2.offsetRoundTrip V2.offsetInverse V2.shortOutput \
  writeOffset readOffset parseOutputV2 encodeOutputV2 outputRoundTrip
audit Decode V2.Decoder.splitPush V2.Decoder.short V2.Decoder.complete V2.Decoder.incomplete \
  V2.Decoder.overLimit V2.Decoder.pending Decode.initial Decode.pollStep Decode.trace Decode.fromDefault Decode.splitOutput

extract Wrapper \
  --start-from crate::frame::encode_frame --start-from crate::frame::encode_output_frame \
  --opaque crate::frame::encode_parts -- \
  --crate-type lib --crate-name proto --edition 2024 "${args[@]}" "${externs[@]}" proto/lib.rs
translate Wrapper
python3 "$skill/forward.py"
lean -DwarningAsError=true -o Forward.olean Forward.lean
cp "$skill/Forwarding.lean" .
audit Forwarding proto.plainArguments proto.outputArguments proto.plainCall proto.outputCall

mkdir Packet
cp "$skill"/Packet/{TypesExternal,FunsExternal}.lean Packet/
python3 "$skill/parts.py"
packing=(
  --include core::iter::adapters::map::Map --include core::iter::adapters::map::_::next
  --include core::iter::traits::iterator::Iterator::map --include core::iter::traits::iterator::Iterator::sum
  --opaque crate::frame::encode_header --opaque crate::frame::FrameType --
  --crate-type lib --crate-name proto --edition 2024 "${args[@]}" "${externs[@]}"
)
extract Borrowed --start-from crate::frame::encode_parts "${packing[@]}" proto/lib.rs
extract Packet --start-from crate::frame::owned_parts "${packing[@]}" encoder/lib.rs
translate Packet TypesExternal Types FunsExternal Funs
cp "$skill/Writer.lean" .
audit Writer Writer.appendParts Writer.sumParts Writer.emit Writer.tooLong \
  Writer.emitProjected Writer.plain Writer.output Writer.roundTrip

mkdir Fields
cp "$skill"/Fields/TypesExternal.lean Fields/
extract Fields \
  --start-from '{impl core::convert::From for crate::message::Viewport}::from' \
  --start-from '{impl core::convert::From for crate::message::ViewportWire}::from' \
  --opaque crate::message::ViewportIntent --opaque crate::message::Profile -- \
  --crate-type lib --crate-name proto --edition 2024 "${args[@]}" "${externs[@]}" proto/lib.rs
translate Fields TypesExternal Types Funs
cp "$skill"/{Payload,Chars}.lean .
audit Payload V2.Json.signedId V2.Json.unsignedId V2.Json.lastMember V2.Json.collapsedMember V2.Json.appendText \
  V2.Json.stringCost V2.Json.charBounds V2.Json.textBounds V2.Payload.sentAccepted \
  V2.Payload.closed V2.Payload.required V2.Payload.extension V2.Payload.profileShape \
  V2.Payload.cursorAfter V2.Payload.viewportShape Payload.profileProjection Payload.profileJson \
  Payload.read Payload.write Payload.sends Payload.roundTrip Payload.witness \
  Payload.check Payload.checkCases Payload.defaultSize

lean -DwarningAsError=true --run Chars.lean > chars.bin

mkdir Gate
cp "$skill"/Gate/{TypesExternal,FunsExternal}.lean Gate/
cp "$skill"/{Access,Conn,Pending,Ownership,Settings}.lean .
json=$(metadata serde_json)
extract Gate \
  --start-from crate::parse_ws_bind --start-from crate::needs_tailnet --start-from crate::address \
  --start-from crate::message_ceiling --opaque core::result::_::map_or --start-from crate::normalized \
  --start-from crate::proxy_ready --start-from crate::browser_ready --start-from crate::callback \
  --start-from crate::finish_upgrade --start-from crate::stream_access --start-from crate::socket_access \
  --start-from crate::proxy_target --start-from crate::tcp_target --start-from crate::tcp_access \
  --start-from crate::inbound --start-from crate::outbound \
  --start-from crate::other --start-from crate::socket_path --start-from crate::parent_mode \
  --start-from crate::socket_mode --start-from crate::tls_files --start-from crate::tls_listener \
  --start-from crate::relayed --start-from crate::relay_result --start-from crate::unix \
  --start-from crate::proxy --start-from crate::listen --start-from crate::origin \
  --start-from crate::default_port --start-from crate::upgrade_timeout --include core::option::_::ok_or \
  --start-from crate::owners::_::readers --start-from crate::owners::_::armed \
  --start-from crate::owners::_::cancel --start-from crate::owners::disconnect \
  --start-from crate::denied_message \
  --start-from crate::parse_operation --start-from crate::invoke --start-from crate::interpret --start-from crate::reject_request \
  --start-from crate::opened::finish \
  --opaque crate::retain_table --start-from crate::_::withdraw --start-from crate::_::restore \
  --start-from crate::_::store_handle --start-from crate::_::collect \
  --start-from crate::opened::create --start-from crate::registry_ids::initial --start-from crate::registry_ids::allocate --start-from crate::registry_ids::observed \
  --start-from crate::_::input --start-from crate::_::viewport --start-from crate::_::after_size \
  --start-from crate::_::end --start-from crate::selected --start-from crate::after_input \
  --start-from crate::handoff --opaque proto::message::Viewport \
  --opaque crate::find \
  --start-from crate::defaults --start-from crate::configure --start-from crate::parse_ring_size \
  --include proto::limits::_::default --include proto::limits::MIB --include core::option::_::is_none_or \
  --include proto::frame::HEADER_LEN --start-from crate::_::reply --start-from crate::_::reply_raw \
  --start-from crate::_::error --start-from crate::_::fatal \
  --start-from crate::first --start-from crate::disconnect --start-from crate::schedule \
  --start-from crate::inspected --include core::option::_::take \
  --start-from crate::fresh --start-from crate::_::clear --start-from crate::register \
  --start-from crate::finished --start-from crate::finish --start-from crate::cancelling --start-from crate::arm_send \
  --start-from crate::follow_ticket --start-from crate::wait_ticket --start-from crate::sent \
  --start-from crate::after_queue --start-from crate::after_write --include core::option::_::as_ref \
  --start-from crate::_::deadline --start-from crate::_::read \
  --start-from crate::_::start --start-from crate::_::hello --start-from crate::_::route \
  --start-from crate::_::drop_close --start-from crate::_::envelope \
  --include proto::message::ACTIVE_SIZE --include proto::VERSION --include proto::limits::cap --include proto::frame::_::eq \
  --include proto::frame::_::is_server --include proto::frame::_::allowed_on --include proto::frame::_::channel_kind \
  --include proto::frame::_::is_json --include proto::frame::_::payload \
  --include core::option::_::and_then --include core::option::_::branch \
  --start-from crate::_::admit --start-from crate::_::open_access --start-from crate::_::writable \
  --start-from crate::keeps_attachment --include proto::message::KEEPS_ATTACHMENT --include proto::message::_::eq \
  --include proto::catalog::method_access --opaque serde_json::value::Value \
  --include core::option::_::filter --include core::option::_::as_deref -- \
  --crate-type lib --edition 2024 -A dead_code -Dwarnings --extern "proto=$proto" --extern "tokio=$(metadata tokio tokio)" --extern "serde_json=$json" "${args[@]}" gate.rs
translate Gate TypesExternal Types FunsExternal Funs
rustc --edition 2024 -Dwarnings --extern "proto=$proto" --extern "proto=${proto%.rmeta}.rlib" \
  --extern "serde_json=$json" --extern "serde_json=${json%.rmeta}.rlib" \
  "${args[@]}" "$skill/verify-wire.rs" -o verify-wire
./verify-wire > Gate/Names.lean
lean -DwarningAsError=true -o Gate/Names.olean Gate/Names.lean
audit Access RustString.toStr_inj V2.Method.listed V2.Method.uniqueNames V2.Method.parse_iff \
  V2.Access.writeRequiresLive V2.Access.sameConnection V2.Access.restrictedUnknown V2.Access.scopedTarget \
  V2.Access.interactCannotCancel V2.Access.beforeParse V2.Access.openScope V2.Access.watchReadOnly V2.Access.localOnly \
  V2.ErrorCode.listed V2.ErrorCode.uniqueNames V2.ErrorCode.keeps_iff \
  Admission.minimum Admission.state Admission.permits Admission.localSend Admission.write Admission.opening \
  Admission.errorName Admission.keep Admission.admit Admission.trace Admission.Example.choices
audit Conn V2.Connection.scopeAdvertised V2.Connection.versionFirst V2.Connection.accepted \
  V2.Connection.helloOnce V2.Connection.closeDoesNotWrite V2.Connection.timeoutFirst \
  V2.Connection.overflowStops V2.Connection.failedHelloStops V2.Payload.welcomeLimits \
  V2.Connection.timerDisabled V2.Connection.requestId V2.Connection.fatalEnvelope V2.Payload.survivingSession \
  V2.Payload.requestIdRoundTrip V2.Payload.versionSent V2.Payload.handshake Rendezvous.bytesRoundtrip \
  Rendezvous.initial Rendezvous.unsigned Rendezvous.signed Rendezvous.versionRead Rendezvous.idRead \
  Rendezvous.outcome Rendezvous.envelope Rendezvous.gateFields Rendezvous.close Rendezvous.receive \
  Rendezvous.sameFrame Rendezvous.parsedRoute Rendezvous.decodedRoute Rendezvous.handshakeThenRequest \
  Rendezvous.Example.helloList Rendezvous.requestHead Rendezvous.welcome Rendezvous.deadline Rendezvous.readFrame Rendezvous.startDefaults
cp "$skill"/{Carrier,Listener,Upgrade,CarExample,Origin,Joined,WebSocket,Browser,Verdict}.lean .
audit Carrier V2.Carrier.{ports,empty,repeated,noScopedControl,requiresUUID,localTLS,tcpNeedsTailnet,timeout} \
  Carrier.{unixPeer,localBind,scheme,modes,allowList,one,pair,more,noValue,scopedWelcome} \
  Carrier.{decoded,number,bindRule,needs,choose,messageLimit,upgrade,normalization}
audit Listener V2.Carrier.{explicit,needsAddress,override,noCommand} \
  Carrier.{socket,modesRequested,proxyTarget,tcpTarget,certFiles,listener,relay,relayResult}
audit Upgrade Carrier.{tcp,denied,upgraded,started}
audit CarExample Carrier.Example.{shape,watch}
audit Origin V2.Carrier.{absent,noOrigin} Carrier.{authorize,browserResponse}
audit Joined Carrier.{trusted,duplicates,absent,scope,allSessions} Carrier.Example.{admission,originCases}
audit WebSocket V2.Carrier.{controls,exact} Carrier.{control,binary,outbound,transport}
audit Browser Carrier.Example.tlsBrowser
audit Verdict V2.Carrier.{noPublicBrowser,oneValue} Carrier.{callback,rejected}

audit Settings V2.Settings.establish Settings.multiplier Settings.checked Settings.bytes Settings.ring Settings.admitted \
  Settings.defaults Settings.configure Settings.library Settings.serve Settings.asymmetric
audit Pending V2.Pending.winner V2.Pending.inactive V2.Pending.completed V2.Pending.persists \
  V2.Pending.noLateReply V2.Pending.reuse V2.Pending.plain V2.Pending.armed Ticket.initial Ticket.clear \
  Ticket.register Ticket.finish Ticket.resolve Ticket.cancel Ticket.canceledCannotWin Ticket.cancelling Ticket.reuse \
  Ticket.queue Ticket.acknowledged Ticket.launch Ticket.arm Ticket.waited Ticket.stopped \
  Ticket.acknowledgedAfterCancel Ticket.sendReuse V2.Pending.sameSession V2.Pending.plainOutstanding \
  Ticket.schedule Ticket.chain Ticket.exhausted Ticket.isolated Ticket.blocked
audit Ownership Ticket.{owners,independent}

cp "$skill"/{Budget,BudgetStep,BudgetTraffic,BudgetExample,BudgetLate}.lean .
audit Budget V2.Writing.fits V2.Writing.oversized V2.Writing.distinct V2.Writing.fallbackOverhead \
  Budget.records Budget.errorFrame Budget.contexts Budget.reply Budget.rawReply Budget.routes Budget.reports \
  Budget.json Budget.page
audit BudgetStep Budget.issued Budget.selectedShape Budget.packetChoice Budget.frameCharge Budget.replyCharge
audit BudgetTraffic Budget.encodedFrame Budget.select Budget.attempted Budget.selectError Budget.capped \
  Budget.rejected Budget.resultShape Budget.subscription
audit BudgetExample Budget.Example.lengths Budget.Example.shape Budget.Example.substitution \
  Budget.Example.diagnosticLength Budget.Example.refusal
audit BudgetLate Budget.Example.argLength Budget.Example.largeItem Budget.Example.fullLength \
  Budget.Example.compactReady Budget.Example.stillSubscribed

(cd "$repo" && cargo build --locked --ignore-rust-version -p base64@0.23.1 --message-format=json) > base64.json
jq -e -s 'length == 2 and .[0].reason == "compiler-artifact" and
  .[0].package_id == "registry+https://github.com/rust-lang/crates.io-index#base64@0.23.1" and
  .[0].features == ["alloc", "default", "simd-unsafe", "std"] and .[0].target.edition == "2021"
  and .[1].success' base64.json >/dev/null
(cd "$repo" && cargo metadata --locked --filter-platform x86_64-unknown-linux-gnu --format-version 1) |
  jq -e --slurpfile build base64.json '
    [.packages[] | select(.name == "server" or .name == "clankermux") | .id] as $callers |
    [ .resolve.nodes[] | select(.id as $id | $callers | index($id)) |
      [.deps[] | select(.name == "base64" and any(.dep_kinds[]; .kind == null)) | .pkg]
    ] == [[$build[0].package_id], [$build[0].package_id]]' >/dev/null
b64=$(metadata base64 base64)
b64src=$(jq -r 'select(.reason == "compiler-artifact") | .target.src_path' base64.json)
cp -R "${b64src%/lib.rs}" base64-src
b64hash=$(cd base64-src && find . -type f -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum | cut -d' ' -f1)
echo "base64 0.23.1 src: $b64hash" | tee -a sources
test "$b64hash" = da5a87860981e1b8aa9aa10278ea1e5e33e960643a753f2f43a70e5606351965
mkdir B64
extract B64 --start-from crate::encode::encoded_len --start-from crate::encode::add_padding \
  --start-from crate::engine::general_purpose::PAD --start-from crate::alphabet::PADDING_SYMBOL -- \
  --edition 2021 --crate-type lib --crate-name base64 --cfg 'feature="alloc"' --cfg 'feature="default"' \
  --cfg 'feature="simd-unsafe"' --cfg 'feature="std"' base64-src/lib.rs
translate B64 Types Funs
cp "$skill/Base64.lean" .
audit Base64 V2.Base64.decode_encode V2.Base64.decode_iff V2.Base64.encode_length \
  V2.Base64.encode_utf8ByteSize V2.Base64.encode_padding V2.Base64.examples V2.Base64.rejects \
  Base64.config Base64.size Base64.byteSize Base64.padding Base64.oneByte Base64.overflow
lean -DwarningAsError=true --run "$skill/Base64Vectors.lean" > base64.txt
rustc --edition 2024 -Dwarnings --extern "base64=$b64" --extern "base64=${b64%.rmeta}.rlib" \
  "$skill/verify-base64.rs" -o verify-base64
./verify-base64

mkdir Ref
cp "$skill"/Ref/{TypesExternal,FunsExternal}.lean Ref/
cp "$skill/Discovery.lean" .
extract Ref --start-from crate::catalog::ref_name --opaque serde_json::value::Value \
  --mir optimized --rustc-arg=-Zinline-mir=yes --rustc-arg=-Zinline-mir-hint-threshold=4 -- \
  --crate-type lib --crate-name proto --edition 2024 "${args[@]}" "${externs[@]}" proto/lib.rs
translate Ref TypesExternal Types FunsExternal Funs
audit Discovery V2.Payload.frameAgreement V2.Payload.uniqueErrors V2.Payload.describeExact \
  V2.Payload.describeSubset V2.Payload.unknownMethod V2.Payload.sendSelection V2.Payload.resizeChanges \
  V2.Payload.numbered V2.Payload.eventTag V2.Payload.exitVariant V2.Payload.sendData V2.Payload.followData \
  V2.Payload.noErrorId V2.Payload.errorId \
  V2.Payload.errorShape V2.Payload.pageShape V2.Payload.subscribedShape \
  V2.Payload.helloShape V2.Payload.helloReceived V2.Payload.requestShape V2.Payload.requestAdmission \
  V2.Payload.welcomeShape V2.Payload.established V2.Payload.resolves Discovery.lookup
cp "$skill/SessionSender.lean" .
audit SessionSender V2.Payload.Fields.fieldsDone V2.Payload.Fields.addField V2.Payload.Fields.one \
  V2.Payload.Fields.object V2.Payload.Fields.obj V2.Payload.Fields.uint V2.Payload.Fields.text \
  V2.Payload.Fields.boolean V2.Payload.Fields.array V2.Payload.Fields.variant \
  V2.Payload.sizeShape V2.Payload.commandShape V2.Payload.attentionShape V2.Payload.recordShape \
  V2.Payload.exitShape V2.Payload.attachmentShape \
  V2.Payload.sessionShape V2.Payload.sessionPage V2.Payload.sessionSubscription \
  Pages.widths Pages.sender Pages.pageWidths Pages.inspectSender Pages.labelSender \
  Pages.listSender Pages.subscribeSender
lean -DwarningAsError=true --run "$skill/DiscoveryExamples.lean"

mkdir Recent
cp "$skill"/Recent/{Types,Funs}External.lean Recent/
cp "$skill"/{RecentProof.lean,verify-recent.rs} .
python3 "$skill/recent.py"
rustc --edition 2024 -Dwarnings verify-recent.rs -o verify-recent
./verify-recent
extract Recent --start-from crate::_::new --start-from crate::get --start-from crate::insert --include core::iter::traits::iterator::Iterator::sum -- \
  --crate-type lib --crate-name recent --edition 2024 -A dead_code recent.rs
translate Recent TypesExternal Types FunsExternal Funs
audit RecentProof V2.Recent.newest V2.Recent.longest V2.Recent.bounded V2.Recent.hit RecentProof.empty RecentProof.initial RecentProof.strings \
  RecentProof.absent RecentProof.lookup RecentProof.query RecentProof.retained \
  RecentProof.total RecentProof.evict RecentProof.publish RecentProof.Example.stale

mkdir History
cp "$skill"/History/{TypesExternal,FunsExternal}.lean History/
cp "$skill/Commands.lean" .
echo 'mod history;' > commands-entry.rs
extract History \
  --start-from crate::history::_::all --start-from crate::history::_::current \
  --start-from crate::history::_::load --mir optimized --rustc-arg=-Zinline-mir=yes \
  --rustc-arg=-Zinline-mir-hint-threshold=4 --include core::iter::adapters::copied::Copied \
  --include core::iter::adapters::copied::_::next --include core::iter::adapters::rev::Rev \
  --include core::option::_::copied --include proto::message::_::clone -- \
  --crate-name entry --crate-type lib --edition 2024 -A dead_code --extern "proto=$proto" "${args[@]}" commands-entry.rs
translate History TypesExternal Types FunsExternal Funs
audit Commands History.current History.currentOutput History.currentNone History.allCommands \
  History.loadCommands History.allAfterLoad History.restoredCurrent History.Example.selection \
  V2.Command.latest History.currentV2 History.persistV2 History.Example.projected

compile Log FunsExternal Funs
audit Follow Follow.parameters Follow.exitCopies Follow.missing Follow.metadata Follow.past Follow.mismatch \
  Follow.delivery Follow.payloadBytes Follow.Example.lastTwo Follow.Example.signal Follow.Example.failed \
  Follow.Example.empty Follow.Example.truncated Follow.Example.pastRecorded
audit LogRefinement Follow.sharedExit V2.Log.known V2.Log.interval V2.Log.readable V2.Log.suffix V2.Log.noAdvance \
  V2.Log.incompleteRecord V2.Log.previousByte V2.Log.readBoth Follow.noData Follow.byteValue \
  Follow.data Follow.result Follow.completionCopies Follow.checked Follow.Example.unsavedSignal \
  V2.Log.noResult V2.Log.invalidFirst V2.Log.zeroBytes V2.Log.unsavedSignal V2.Log.fullWindow
audit Record Record.completed Record.launch Record.selection Record.Example.crlf \
  Record.Example.overBudget Record.Example.damaged Record.Example.missing

mkdir Plain
cp "$skill"/Plain/{TypesExternal,FunsExternal}.lean Plain/
cp "$skill/Snapshot.lean" .
extract Plain \
  --start-from crate::_::store_ready --start-from crate::_::store_step \
  --start-from crate::_::push --opaque core::ops::range::Bound \
  --start-from crate::ready_end --start-from crate::step_end \
  --include core::option::_::branch --include core::bool::_::then_some -- \
  --crate-type lib --edition 2024 -A dead_code snapshot.rs
translate Plain TypesExternal Types FunsExternal Funs
audit Snapshot scannerRoom headerLen envelopeLen recordShort recordFull lookFrontier \
  readyFrontier stepFrontier SnapshotExample.lookahead SnapshotExample.firstReady

compile SnapshotTransfer FunsExternal Funs
audit SnapshotTransferProof \
  V2.SnapshotTransfer.{scanBounds,Started.frontier,During.conserves,Complete.conserves,InFlight.interrupt,Complete.interrupt} \
  SnapshotTransferProof.{wireBytes,wireHeader,scan,ready,priority,charge,chargedPriority,inactive,delay,boundary,advertise,start,chunk} \
  SnapshotTransferProof.{liveBatch,Served.follows,progress,complete,Example.history,Example.truncated,Example.urgent}

cp "$skill"/{SnapshotStepProof.lean,SnapshotStepVectors.lean,verify-steps.rs} .
audit SnapshotStepProof V2.Client.SnapshotStep.{bounds,cutAt,rebase,stable,received,images,retained,retainedHeader} \
  SnapshotStepProof.{cursor,nativeStep,afterPage,whenBuffered,offeredPrefix,afterPush,compact,push,offeredPush,readyStore,stepPush}
rustc --edition 2024 -Dwarnings verify-steps.rs
lean -DwarningAsError=true --run SnapshotStepVectors.lean | ./verify-steps

cp "$skill"/{SnapshotCapture,SnapshotCaptureTransfer}.lean .
audit SnapshotCapture \
  V2.SnapshotCapture.{coherent,exactCut,waitsOnly,lastObservation,timeout,parkSuccess,parkImage,retryExample,Coherent.transfer} \
  SnapshotCapture.{live,reset,route,unreadable,noLive,changed,parked,limits,deadline,failed,onFailure} \
  SnapshotCapture.{initial,revisions,empty,discard,invalidate,remember,success,otherSession,witness,requested}
audit SnapshotCaptureTransfer SnapshotCapture.handoff

compile Life FunsExternal Funs

compile Held FunsExternal Funs
audit Bootstrap V2.Client.charged V2.Client.dispatch V2.Client.fits V2.Client.attemptedPrefix V2.Client.finish_iff \
  Bootstrap.limits Bootstrap.ending Bootstrap.firstOutput Bootstrap.buffered Bootstrap.finish Bootstrap.replay \
  Bootstrap.rejectedEnd Bootstrap.unexpectedEnd \
  Bootstrap.accumulate Bootstrap.drain Bootstrap.inactive Bootstrap.completedExit Bootstrap.replayQueue Bootstrap.Example.replay

audit Life \
  V2.Lifecycle.{active,closed,plain,created,hidden,stopPending,stopKnown,survives,retires,once} \
  V2.Lifecycle.{pending,savedUsesDisk,unsavedAfterRetire,repeated,keepsResult} \
  Life.{classify,endCall,releaseHeld,close,guards,ended,receiver,visible,observe,query,get,retain} \
  Life.{registerScreen,registerCommand,cancel,withdraw,removeNow,dispatch,afterRemoval}

audit PublicationRetirement Publication.retirement Publication.lateChange
audit PublicationRemoval Publication.removeNow
cp "$skill"/Refresh*.lean .
audit Refresh V2.Refresh.{boundary,numbered,listCut,excludes} \
  Refresh.{eventFields,epoch,beginPage,beginCursor,refreshPage,relist,publish,replayRefused}
audit RefreshRemoval Refresh.afterRetire Refresh.lateRemoval
audit RefreshExample Refresh.Example.late Refresh.Example.restart
audit RefreshBudget Refresh.offeredPage
audit RefreshWriter Refresh.liveOffer Refresh.offeredEvent Refresh.Example.{receiverAfterError,afterSubstitution}

mkdir Consumer
cp "$skill"/Consumer/{TypesExternal,FunsExternal}.lean Consumer/
cp "$skill"/{ConsumerProof,ConsumerExample}.lean .
extract Consumer --start-from crate::ask --start-from crate::start --start-from crate::append \
  --opaque proto::message::Session --include core::option::_::map \
  --include core::option::_::default --include proto::message::_::default -- \
  --crate-type lib --edition 2024 -Dwarnings --extern "proto=$proto" "${args[@]}" consumer.rs
translate Consumer TypesExternal Types FunsExternal Funs
audit ConsumerProof \
  V2.Refresh.{restart,replay,applied,reset,publication,live,included,page} \
  V2.Refresh.{tracks,ready,caughtUp,initialPage,scanned,rescan,interrupted,resumed} \
  V2.Refresh.{prefixApplied,appliedPrefix,afterDelay} \
  ConsumerProof.{epoch,fields,rawStart,refresh,subscribed,dispatch,rawAppend,follow,watching}
audit ConsumerExample ConsumerProof.Example.removed ConsumerProof.Example.foreign

compile Marker FunsExternal Funs
audit MarkerFile V2.MarkerFile.persisted V2.MarkerFile.publication V2.MarkerFile.recovered \
  MarkerFile.create MarkerFile.publish MarkerFile.opening MarkerFile.notFound MarkerFile.completion \
  MarkerFile.diskResponses MarkerFile.afterRemoval \
  MarkerFile.Example.found MarkerFile.Example.interrupted MarkerFile.Example.writeRefused

mkdir Delivery
cp "$skill"/Delivery/{TypesExternal,FunsExternal}.lean Delivery/
cp "$skill"/DetachProof.lean .
python3 "$skill/route.py"
extract Delivery --start-from crate::route --include proto::frame::_::eq --include proto::frame::HEADER_LEN \
  --include core::option::_::branch --include core::bool::_::then_some \
  --opaque crate::_::json --opaque crate::serde_json --opaque crate::decode_object --opaque crate::Oracle \
  --opaque crate::Loss --opaque crate::Decode --include proto::message::KEEPS_ATTACHMENT \
  --include proto::message::_::eq --include core::option::_::replace --include core::option::_::as_ref -- \
  --crate-type lib --edition 2024 -Dwarnings --extern "proto=$proto" "${args[@]}" delivery.rs
translate Delivery TypesExternal Types FunsExternal Funs
audit DetachProof V2.Detach.{sizes,fits,preserves,full} DetachProof.Strict.checked \
  DetachProof.Bounded.{frame,same,written,once,retry} DetachProof.{length,bytes,small,lost,selected} \
  DetachProof.{route,ignored,written,payload,conforms,different}

compile Drain FunsExternal Funs
audit Drain V2.OutputLog.{deadline,failedWrite,chunkRaw,prefixLength,outputRaw,targets} OutputLog.readOutput
audit OutputLog V2.OutputLog.unsaved OutputLog.wait OutputLog.managed OutputLog.created OutputLog.retirement \
  OutputLog.Example.failedLog OutputLog.Example.flushFailure OutputLog.Example.race
audit StreamSourceProof V2.StreamSource.{run_append,sealed,initial,preserve,valid,resizeBatch,exampleSignal,streamBytes,markerBound} \
  StreamSourceProof.{create,output,collect,legal,resized,refineWrites,sealed,joined,drained,driven,Example.failedLog}

audit ProgramProof V2.Program.noFreshReport V2.Program.ackOnce V2.Program.stored \
  V2.Program.restoredLimit ProgramProof.clone ProgramProof.acknowledge ProgramProof.insert \
  ProgramProof.discarded ProgramProof.load ProgramProof.restoredAck ProgramProof.projection
audit AckProof ProgramProof.sessionAck ProgramProof.controlAck ProgramProof.restore ProgramProof.Example.restoreAck
echo 'import V2.AutoAck' > AutoAckRules.lean
audit AutoAckRules V2.Client.AutoAck.{membership,permitted,gated,bound,quiet,coalesced,settlement,obsolete} \
  V2.Client.AutoAck.Example.{stale,focus,repeated,changes,switch,reopen,intervening}

audit RemovalProof V2.Program.rootClear V2.Program.clearBoundary V2.Program.survivors \
  V2.Program.transientOnce V2.Program.evictionOldest V2.Program.noEviction \
  RemovalProof.beneath RemovalProof.clear RemovalProof.dropTransient RemovalProof.eviction \
  RemovalProof.Example.removals
audit ReportProof V2.Program.replacement V2.Program.putOrder V2.Program.preservesOrder \
  V2.Program.reportBound ReportProof.update ReportProof.session ReportProof.cleanup \
  ReportProof.allowed ReportProof.prompt ReportProof.onExit ReportProof.initial ReportProof.projection
audit AttentionProof V2.Program.segment V2.Program.winner V2.Program.inspectOrder V2.Program.reportSorted \
  V2.Program.resolvedAck AttentionProof.slashParent AttentionProof.app AttentionProof.resolved AttentionProof.all \
  AttentionProof.priority AttentionProof.lex AttentionProof.scoreOf AttentionProof.attention \
  V2.Program.Clock.store V2.Program.loadClock V2.Program.Clock.filter V2.Program.Clock.report \
  V2.Program.Clock.clean V2.Program.Clock.acknowledge V2.Program.Clock.complete \
  AttentionProof.inspectComplete AttentionProof.Example.views

cp "$skill/Observed.lean" .
audit Observed Observed.reasonProjection Observed.session Observed.announcement Observed.report Observed.Example.eviction

mkdir Shell
cp "$skill"/{Shell.lean,verify-commands.rs} .
cp "$skill/Shell/FunsExternal.lean" Shell/
printf 'module\npublic import History.TypesExternal\npublic import Recent.Types\npublic import Status.Types\n' >Shell/TypesExternal.lean
rustc --edition 2024 -Dwarnings -A dead_code --extern "proto=$proto" --extern "proto=${proto%.rmeta}.rlib" \
  "${args[@]}" verify-commands.rs -o verify-commands
./verify-commands
extract Shell --start-from crate::_::flush_turn --start-from crate::_::semantic_prompt \
  --start-from crate::_::command_end --start-from crate::init --opaque crate::_::current \
  --include proto::message::_::eq -- \
  --crate-name shell --crate-type lib --edition 2024 -A dead_code --extern "proto=$proto" "${args[@]}" shell.rs
translate Shell TypesExternal Types FunsExternal Funs
audit Shell \
  V2.Command.applyCeiling V2.Command.Observed.flushCeiling \
  V2.Command.appliesWithin V2.Command.stable V2.Command.Observed.bounded V2.Command.Observed.ordered \
  V2.Command.Observed.coalesced V2.Command.Observed.redraw V2.Command.Observed.missedRetained V2.Command.Observed.stale \
  Shell.projection Shell.initial Shell.current Shell.push Shell.applyMark Shell.same Shell.changed Shell.mark Shell.retain \
  Shell.primary Shell.callbacks Shell.delivery Shell.flushTurn Shell.batchAfterLoad Shell.persistedAfterLoad \
  Shell.callbackHistory Shell.Example.history Shell.Example.reducedLimit

cp "$skill"/{Last,LastReplay}.lean .
audit Last V2.Last.prompt V2.Last.marked V2.Last.unavailable V2.Last.retained Last.current Last.selected Last.parked Last.live
audit LastReplay V2.Last.formatted Last.prepared Last.handoff

mkdir AttachmentEndModel
cp "$skill"/AttachmentEndModel/{TypesExternal,FunsExternal}.lean AttachmentEndModel/
cp "$skill/AttachmentEnd.lean" .
python3 "$skill/AttachmentEnd.py"
extract AttachmentEndModel --start-from crate::_::attachments_finished \
  --start-from crate::_::close_attachments --start-from crate::_::close_finished_attachments \
  --start-from crate::remove --start-from crate::gate --start-from crate::stop --start-from crate::timer \
  --start-from crate::grace --start-from crate::missing \
  --start-from crate::close --start-from crate::error --start-from crate::winner --start-from crate::surplus \
  --start-from crate::_::received --start-from crate::reason --start-from crate::lookup --start-from crate::detached \
  --start-from crate::session::printable --include core::option::_::map_or --include core::option::_::is_some_and \
  --include core::option::_::clone --include proto::message::_::eq --include proto::limits::cap -- \
  --crate-type lib --edition 2024 -A dead_code --extern "proto=$proto" "${args[@]}" closing.rs
translate AttachmentEndModel TypesExternal Types FunsExternal Funs
audit AttachmentEnd \
  V2.AttachmentEnd.{oneWinner,closeFirst,terminal,controlExample,detachFound,selected,immediate} \
  V2.AttachmentEnd.{explicitGrace,automaticGrace,grace,alreadyRemoved,rejoin} \
  AttachmentEnd.{allFinished,closeFinished,closeAll,gate,requested,stopped,retired,elapsed,cleanup} \
  AttachmentEnd.{explicitTicket,expiryTicket,deferredExpiry,contenders} \
  AttachmentEnd.{closeRequest,received,registryId,reasonLimit,cleaned,search,detached}

audit PublicationVocabulary V2.Publication.{ackReasons,reportReasons,restoreReasons,cleanupReasons} \
  Observed.validEvents Publication.{stateName,ackNames,reasonName,closedName,progressName}

cp "$skill"/{ActivationProof,RegistryIds,OpenProof,Offer,Registration,Process,Accepted,Inbound,OpeningExample,CleanBridge,Publish,Beginning}.lean .
audit ActivationProof V2.Activation.{deferred,atExit,residual,fabricated} \
  ActivationProof.{initial,lastViewer,parked,finished,chunk,attempts,after,actions,served,hello}
audit RegistryIds V2.Opening.Registry.{distinct,unique,live,wrap} RegistryIds.{initialized,calls,index,step,total,noReuse,rollover}
audit OpenProof V2.Opening.{stopping,reused,expired,future,noReport,Attempt.reserved,Attempt.rejected} \
  OpenProof.{fields,channel,decoding,capacity,profileCopy,initial,engine,validate,attached,permit}
audit Offer OpenProof.{proposal,handle,restored,later}
audit Registration V2.Opening.{textBound,replacement,exampleText} OpenProof.{clientText,inserted,registered}
audit Process OpenProof.{checked,verified,authorized,entered,opening,reservation,routed}
audit Accepted OpenProof.{accepted,grow,resumeLater}
audit Inbound OpenProof.{lookupId,selected,allowed,success,event,joined}
audit OpeningExample OpenProof.Example.success

cp "$skill"/{ChannelTable,ChannelRows,Replacement,ChannelReserve,ChannelFinish,ChannelRoute,ChannelInstall,ChannelReuse}.lean .
audit ChannelTable Slots.{withdraw,put,keep,collect,gone,targeted,others,closeTarget,withdrawnClose}
audit ChannelRows V2.Channels.{reopen,rollover,replaced,pendingJoin,collisionHolds} Slots.{slotView,erased,used,retained,removed}
audit Replacement Slots.{reset,restart}
audit ChannelReserve Slots.reserve
audit ChannelFinish Slots.{issued,installedClose,refused}
audit ChannelRoute Slots.{beforeCall,route,ready}
audit ChannelInstall Slots.{reserved,install}
audit ChannelReuse Slots.{usable,occupied,joined}
cp "$skill"/{InstanceProof,TraceCheck,Continuation,LiveTrace}.lean .
audit InstanceProof V2.Instances.{append,packets,segment,sealed,foreignInstall,reuse,ignore,typed,interrupted} \
  InstanceProof.{place,segment,present,marked} InstanceProof.Example.existsTrace
audit TraceCheck V2.FirstBad.{untilIndex,atIndex,accepted,same,valid,allSlots,first} \
  InstanceProof.Across.accepted InstanceProof.exported InstanceProof.Example.included
audit Continuation InstanceProof.continueLive
audit LiveTrace InstanceProof.Example.liveTrace
audit CleanBridge OpenProof.printable
audit Publish ActivationProof.publish ActivationProof.deferred
audit Beginning Beginning.parked Beginning.handoff

mkdir Queue WriteTurn
cp "$skill"/Queue/{TypesExternal,FunsExternal}.lean Queue/
cp "$skill"/WriteTurn/{TypesExternal,FunsExternal}.lean WriteTurn/
cp "$skill"/{InputProof.lean,WriteProof.lean,pty_writer.rs} .
extract Queue \
  --start-from crate::_::queue_input --include core::option::_::as_ref -- \
  --crate-type lib --edition 2024 -Dwarnings --extern "proto=$proto" --extern "tokio=$(metadata tokio tokio)" \
  "${args[@]}" input.rs
translate Queue TypesExternal Types FunsExternal Funs
audit InputProof V2.Input.{bounded,receiverGone,overlap} InputProof.{unitFields,distinctCallbacks,stateFields} \
  InputProof.{notRunning,overflow,offer,bridge,queue,inactive,receiverGone}

cp "$skill"/{WriterServeProof,Preflight,Together,Threshold,Closed,WriterRecovery,Pause}.lean .
audit WriterServeProof V2.Serve.{urgent,loss,tie,interrupted} \
  WriterServeProof.{gate,branch,winner,allowed,afterOffer,recoveryGate,restart,chunkGate,bootstrap,interrupted}
audit Preflight WriterServeProof.{preflight,timely,echo,dispatch,awake}
audit Together WriterServeProof.{follow,turn}
audit Threshold WriterServeProof.Example.{exited,threshold}
audit Closed WriterServeProof.{refused,exhausted,closedDrain}
audit WriterRecovery WriterServeProof.{missed,distinctHandles,observedPrefix,recoverLive,Example.repeated}
audit Pause WriterServeProof.pauseBefore
cp "$skill"/{Captured,CapturedExample}.lean .
audit Captured WriterServeProof.{retained,captured}
audit CapturedExample WriterServeProof.Example.exitCaptured

extract WriteTurn --start-from crate::write_input --opaque crate::_::ready --opaque crate::Key -- \
  --crate-type lib --edition 2024 -Dwarnings pty_writer.rs
translate WriteTurn TypesExternal Types FunsExternal Funs
audit WriteProof V2.Input.total V2.Input.bound \
  WriteProof.{callbackFields,complete,append,next,turn,run,write,receiptFields,ordered,Example.retry}

mkdir Launch
cp "$skill"/Launch/{TypesExternal,FunsExternal}.lean Launch/
cp "$skill/Launch.lean" .
python3 -B "$skill/launch.py"
extract Launch --start-from 'crate::_::run' --start-from 'crate::_::create' \
  --start-from crate::runner::screen --opaque crate::retain \
  --opaque crate::contains --start-from crate::terminal --start-from crate::spawn_error \
  --start-from crate::fallback --start-from crate::spawn \
  --include proto::limits::cap --include core::option::_::unwrap_or_default --include core::option::_::transpose \
  --include core::option::_::take --include core::option::_::cloned \
  --start-from crate::descriptors::plain --start-from crate::descriptors::terminal \
  --opaque crate::descriptors::_::stdin --opaque crate::descriptors::_::stdout \
  --opaque crate::descriptors::_::stderr --opaque crate::descriptors::_::kill_on_drop \
  --start-from crate::kept_or_none --opaque crate::keep_log --opaque crate::File --opaque crate::tempfile \
  --start-from crate::started --start-from crate::may_log --opaque crate::log --start-from crate::login --start-from crate::program \
  --start-from crate::size --start-from crate::blank \
  --start-from crate::park --start-from crate::route --opaque crate::pipe \
  --include proto::message::_::default --include core::option::_::default \
  --include core::option::_::clone --include core::tuple::_::default --opaque crate::lookup \
  --opaque crate::bytes --opaque crate::strings --opaque crate::pairs -- \
  --crate-type lib --edition 2024 -A dead_code --extern "proto=$proto" "${args[@]}" launch.rs
translate Launch TypesExternal Types FunsExternal Funs
audit Launch V2.Launch.parkable V2.Launch.commandValid V2.Launch.inheritedIgnored \
  V2.Launch.terminalNames V2.Launch.plainEnv V2.Launch.noLaunch V2.Launch.defaultScreen \
  V2.Launch.runNeedsLog V2.Launch.launchExamples V2.Launch.noScreenForPipe \
  V2.Launch.cwdOfAdmission V2.Launch.successfulStart V2.Launch.registerOnce LaunchCheck.utf8Length LaunchCheck.deref \
  LaunchCheck.containsNul LaunchCheck.byteCount LaunchCheck.words LaunchCheck.overrides \
  LaunchCheck.cap LaunchCheck.check LaunchCheck.retainEnv LaunchCheck.copyShell \
  LaunchCheck.prepared LaunchCheck.loginFallback LaunchCheck.create LaunchCheck.run \
  LaunchCheck.spawnFailure LaunchCheck.spawned LaunchCheck.screenWriter \
  LaunchCheck.getPut LaunchCheck.ptyNames LaunchCheck.terminal LaunchCheck.route \
  LaunchCheck.launchRun LaunchCheck.launchCreate LaunchCheck.plainStdio LaunchCheck.terminalStdio \
  LaunchCheck.started LaunchCheck.response LaunchCheck.winsize LaunchCheck.parking LaunchCheck.defaults \
  LaunchCheck.splitProgram LaunchCheck.registration LaunchCheck.attributes LaunchCheck.createResult LaunchCheck.Example.launched

cp "$skill"/{Validation,ArmProof}.lean .
lean -DwarningAsError=true -o Validation.olean Validation.lean
lean -DwarningAsError=true -o ArmProof.olean ArmProof.lean
cp "$skill/WaitTickets.lean" .
audit WaitTickets Wait.ticket Wait.sendTicket

for name in Resolve Selection Clock Remaining Outcome Fallback Observe Epoch EpochExample Relock; do
  cp "$skill/$name.lean" .
  lean -DwarningAsError=true -o "$name.olean" "$name.lean"
done
cp "$skill/WaitAckRecord.lean" .
audit WaitAckRecord V2.Program.AfterExit.stable V2.Program.AfterExit.noReport ProgramProof.exitRows \
  V2.Wait.ackRecord Wait.ackRecord V2.Wait.Example.afterExit
cp "$skill/RelockExample.lean" .
audit RelockExample Wait.parkedMatch Wait.livePoll Wait.parkedPoll Wait.Example.{relockAgreement,relockMismatch}

cp "$skill/OutputTurn.lean" .
audit OutputTurn Wait.SameArm.preserves Wait.literalTurn Wait.regexTurn Wait.Turn.{removed,expired,timeout}

cp "$skill"/{WaitLeg,WaitRun,WaitStart,WaitRunExample}.lean .
audit WaitLeg V2.Wait.{grows,relock,advances,single,longer} Wait.Leg.Align.{sameHandle,check,alreadyRemoved} Wait.Active.shifted
audit WaitRun Wait.{continuous,activeWait,activeSend}
audit WaitStart Wait.waitRun Wait.sendRun
audit WaitRunExample V2.Wait.Witness.{spurious,notGrowth,split,resize} Wait.Example.acrossChecks

cp "$skill"/{WaitSpawn,SendExample}.lean .
audit WaitSpawn Wait.spawn
audit SendExample Wait.Example.{emptyLiteral,liveZero,lateTrace,lateSend}

cp "$skill/ParkedExample.lean" .
audit ParkedExample V2.damagedText V2.validText \
  V2.Wait.{anchorBound,sendFresh,floorBound,markerBounds,miss,wins,removed,timeoutCursor,stillPending} \
  V2.Wait.{timeoutBound,zeroChecksOnce,expiredWhileSearching,exitWins,statusOnly,heldCheck} \
  V2.Wait.{pendingFallback,noExtraCheck,expiredFinal,timeoutAt,searched,eviction} \
  Wait.{utf8,intoBytes,invokes,liveCursor,parkedCursor,shift,textSlice,statusClone} \
  Wait.{lifting,liftingMax,liftingMin,liftingDue,cloneExit,testDue,testTimeout,computeQuiet,pending} \
  Wait.{remaining,timerSpec,outputSome,promptSpec} \
  Wait.{validate,anchor,initWait,initSend,arm,forSend,livePosition,parkedPosition} \
  Wait.{recordProjection,testStatus,picks,selection,statusSpec,orderedReports,prompt} \
  Wait.{recheck,latest,elapsed,quietDue,remainingSpec,fallback,fallbackSpec,liveObserve,parkedObserve} \
  Wait.{scan,miss,removed,hit,liveMatch,sameClock,preserved,sameSample,admissible} \
  Wait.Example.{restored,clockControl,parkedZero}

mkdir Shutdown
cp "$skill"/Shutdown/{TypesExternal,FunsExternal}.lean Shutdown/
cp "$skill/Shutdown.lean" .
python3 -B "$skill/shutdown.py"
extract Shutdown --start-from crate::_::park_if --start-from crate::_::stop --start-from crate::_::routine \
  --start-from crate::_::child --start-from crate::worker --start-from crate::ending \
  --start-from crate::screen_key --start-from crate::watch_key --start-from crate::again \
  --start-from crate::matches --opaque crate::Session --opaque crate::_::gone \
  --opaque crate::_::running --include core::option::_::cloned -- \
  --crate-type lib --edition 2024 -A dead_code --extern "proto=$proto" "${args[@]}" shutdown.rs
translate Shutdown TypesExternal Types FunsExternal Funs
audit Shutdown V2.Admission.{precheck,rejected,request,automatic,expiry,grace,overlap,laterToken} \
  V2.Admission.{drained,pending,afterWait,transferred} V2.Shutdown.{fullBarrier,blockedAdmission,unlocked} \
  V2.Shutdown.routineTarget ShutdownCheck.parkIf V2.Shutdown.admissionClosed V2.Shutdown.inheritedCancellation \
  V2.Shutdown.admittedLaunches V2.Shutdown.sharedDeadline V2.Shutdown.alreadyPublished \
  V2.Shutdown.firstTimeout V2.Shutdown.closingWatch V2.Shutdown.blockedLaunch \
  V2.Shutdown.blockedWatch V2.Shutdown.blockedJoin V2.Shutdown.barriers V2.Shutdown.failedJoins \
  V2.Shutdown.attempted V2.Shutdown.exampleTimeout ShutdownCheck.schedule V2.Shutdown.runWithoutLog \
  V2.Shutdown.watchOrder ShutdownCheck.runWithoutLog ShutdownCheck.waiting ShutdownCheck.joinUntilEmpty \
  ShutdownCheck.registeredWatch ShutdownCheck.registeredExample \
  ShutdownCheck.admission ShutdownCheck.refused ShutdownCheck.refusedRun ShutdownCheck.routine \
  ShutdownCheck.cancelled ShutdownCheck.project ShutdownCheck.snapshot ShutdownCheck.draining \
  ShutdownCheck.present ShutdownCheck.save ShutdownCheck.notices ShutdownCheck.closing

cp "$skill"/Channel{,Input,Report,Example,Send}.lean .
audit Channel V2.Channel.{absent,failedBeforePermission,lostBeforeWrite,reportsOnlyWhenLive,endRace,refused,first} \
  Receive.{input,firstCheck,viewport,parsed,encoded,fallback,report}
audit ChannelInput Receive.{predicate,record,forwarded,converted,livePath,enqueue,selectedAt,deliveryAttempt}
audit ChannelReport Submission.{locate,submit,claim,process} Receive.{status,secondCheck,delivery}
audit ChannelExample Receive.Example.{twoBytes,rejected,resized}
audit ChannelSend Offer.{endpoints,submitted,schedule,ack,unrelated,queuedWrite,Example.cancelled}

mkdir Charges Regions
cp "$skill"/Charges/{TypesExternal,FunsExternal}.lean Charges/
cp "$skill"/Regions/{TypesExternal,FunsExternal}.lean Regions/
cp "$skill"/{ReadCharges.lean,ReadRegions.lean,ReadTextCases.lean,verify-readtext.rs} .
python3 "$skill/readtext.py"
readtext_args=(--crate-type lib --edition 2024 -A dead_code -Dwarnings --extern "proto=$proto" "${args[@]}")
extract ChargeValues --start-from crate::fits_json --consts values -- "${readtext_args[@]}" readtext.rs
extract Charges --start-from crate::fits_json --start-from crate::fragment --start-from crate::whole \
  --opaque crate::json_len::BYTE_LENGTHS --include core::iter::traits::iterator::Iterator::sum -- \
  "${readtext_args[@]}" readtext.rs
python3 "$skill/charges.py"
translate Charges Values TypesExternal Types FunsExternal Funs
audit ReadCharges \
  V2.Read.rejoinLines V2.Read.longestSuffix V2.Read.fitSuffix V2.Read.wholeOrScalars V2.Read.noCut \
  V2.Read.interior V2.Read.boundary V2.Read.styledBound V2.Read.bounded V2.Read.examples \
  ReadCharges.table ReadCharges.scalar ReadCharges.utf8 ReadCharges.lookup ReadCharges.sum \
  ReadCharges.jsonLen ReadCharges.fitsJson ReadCharges.charLen ReadCharges.whole \
  ReadCharges.fragment ReadCharges.exampleBudget

extract Regions --start-from crate::select --start-from crate::options --start-from crate::probe \
  --opaque crate::Term --opaque crate::_::screen_top --opaque crate::_::row_continues \
  --opaque crate::_::alternate_screen --opaque crate::internal --include core::result::_::map_err -- \
  "${readtext_args[@]}" --crate-name readtext regions.rs
translate Regions TypesExternal Types FunsExternal Funs
audit ReadRegions V2.Read.logicalLinesSelected V2.Read.wraps ReadRegions.historyStart \
  ReadRegions.select ReadRegions.options ReadRegions.probe ReadRegions.exampleProbe
sha256sum readtext.rs regions.rs row-check.rs ChargeValues.llbc Charges.llbc Regions.llbc Charges/Values.lean >> sources
lean -DwarningAsError=true --run ReadTextCases.lean > readtext.bin
rustc --edition 2024 -Dwarnings --extern "proto=$proto" --extern "proto=${proto%.rmeta}.rlib" \
  --extern "serde_json=$json" --extern "serde_json=${json%.rmeta}.rlib" \
  "${args[@]}" verify-readtext.rs -o verify-readtext
./verify-readtext | tee -a diagnostics

extract Utf8Step --start-from crate::step -- --crate-type lib --crate-name utf8step --edition=2024 -Dwarnings utf8step.rs
translate Utf8Step Width Types Funs
sha256sum Utf8Step.llbc Utf8Step/Width.lean >> sources
cp "$skill"/{Utf8Width,Utf8Advance,Utf8Damaged,Utf8Run}.lean .
audit Utf8Width Utf8Width.{table,mask,second}
audit Utf8Advance Utf8Width.checked
audit Utf8Damaged V2.Utf8.{two,three,four,twoBytes,threeBytes,fourBytes,translation,consumed,accept} \
  Utf8Width.{invalid,source,matchesStep,converted}
audit Utf8Run Utf8Width.{fetched,suffix,complete}

mkdir TextFilter
cp "$skill"/TextFilter/{TypesExternal,FunsExternal}.lean TextFilter/
cp "$skill"/{TextFilter.lean,Ground.lean,TailStream.lean,TailEnd.lean,TailByte.lean,TailLoop.lean,TextFilterOracle.lean,TextFilterOracle.rs} .
python3 "$skill/TextFilter.py"
extract TextFilter \
  --opaque crate::vt::_::feed --opaque crate::is_ground --start-from crate::_::slow --start-from crate::_::settle \
  --start-from crate::_::ground --opaque crate::ascii --opaque crate::decode \
  --start-from crate::limit --start-from crate::live --start-from crate::parked --start-from crate::_::interrupt \
  --opaque crate::vt::Vt --include proto::message::TAIL_MAX_BYTES --include proto::limits::cap -- \
  --crate-name text_filter --crate-type lib --edition 2024 -A dead_code -Dwarnings \
  --extern "proto=$proto" "${args[@]}" text_filter.rs
translate TextFilter TypesExternal Types FunsExternal Funs
audit TextFilter V2.Tail.split V2.Tail.stepFits V2.Tail.foldFits V2.Tail.settled V2.Tail.bounds \
  V2.Tail.recordFits V2.Tail.progress V2.Tail.pending V2.Tail.partialCharacter V2.Tail.oversized \
  V2.Tail.partialLine V2.Tail.cutResume V2.Tail.literalReadings V2.Tail.groupedCRLF V2.Tail.stableOnResume V2.Tail.trailingCR \
  TailCaller.requested TailCaller.parkedPage TailCaller.livePage \
  TailCaller.cost TailCaller.emit TailCaller.interrupt
audit Ground V2.Tail.Text.buffered TailCaller.input
audit TailStream Tail.chunks Tail.filtered Tail.scanByte Tail.plainRun Tail.plainPage Tail.burst
audit TailEnd TailCaller.restore TailCaller.groundReady TailCaller.settle
audit TailByte TailCaller.slow
audit TailLoop TailCaller.unchanged TailCaller.fold TailCaller.run
lean -DwarningAsError=true --run TextFilterOracle.lean >tail-cases
rustc --edition 2024 --crate-name tail_oracle -Dwarnings \
  --extern "proto=$proto" --extern "proto=${proto%.rmeta}.rlib" "${args[@]}" TextFilterOracle.rs -o tail-oracle
./tail-oracle <tail-cases
cp "$skill"/{RecordText,FilteredPages,FilterExample,PlainExample}.lean .
audit RecordText V2.Recorded.complete V2.Recorded.short V2.Recorded.context V2.Recorded.countBound \
  Record.selectedText Record.composed Record.recordText Record.filterCount Record.selectedPlain Record.recordPlain
audit FilteredPages V2.Recorded.selectedLength Tail.liveRun Record.recordRun
audit FilterExample FilterExample.pending FilterExample.windows
audit PlainExample V2.Tail.{incompletePage,invalidCounterexample,controlStrings,restartWindows} PlainExample.tail PlainExample.record

mkdir Inspect
cp "$skill"/Inspect/{TypesExternal,FunsExternal}.lean Inspect/
cp "$skill"/{ReadIndex,ReadDispatch,ReadProof,ReadCall,ReadFormatter,ReadHelpers,ReadSender,ReadEffects,TailSender}.lean .
cp "$skill/read-native.rs" .
python3 "$skill/inspect.py"
extract Inspect --start-from crate::read --opaque crate::Recent --opaque crate::_::get --opaque crate::_::insert \
  --opaque 'crate::snapshot::*' --opaque crate::internal --include proto::message::_::eq --include core::tuple::_::eq \
  --include proto::message::_::default --include core::option::_::unwrap_or_default --include proto::limits::cap -- \
  --crate-type lib --crate-name inspect --edition 2024 -A dead_code -Dwarnings --extern "proto=$proto" "${args[@]}" observe.rs
translate Inspect TypesExternal Types FunsExternal Funs
audit ReadIndex V2.Read.{invalidFirst,parkedCommand,rendered,metadata,cached,keyFields,reuse,publish,failure} \
  ReadIndex.{format,rows,stamp,same,law,injective,observed,query,publish}
audit ReadDispatch ReadDispatch.{format,selected,invalid,lookup,missing,dispatch,writeback}
audit ReadProof ReadProof.{metadata,last,partialScreen,route}
audit ReadCall ReadProof.{charge,miss,serveCorrect,caps,format,read,afterQuery,inserted}
cp "$skill/ReadCache.lean" .
audit ReadCache ReadProof.CacheTrace.{built,saved,forRead,resident}
audit ReadFormatter ReadProof.Formatter.terminal
audit ReadHelpers ReadProof.{selection,replay,live,restored}
audit ReadSender V2.Payload.{readFields,readShape} ReadProof.{sender,success,rejection,handlerFailure}
audit ReadEffects ReadProof.{noInsert,rejectedRead}
audit TailSender V2.Payload.{tailFields,recordedFields,pageTruncation,recordedPage,tailShape,recordedShape} \
  TailCaller.outcome Record.outcome
python3 "$skill/read-native.py"
sha256sum observe.rs read-pair.rs Inspect.llbc >> sources
rustc --edition 2024 -Dwarnings --crate-name read_native \
  --extern "proto=$proto" --extern "proto=${proto%.rmeta}.rlib" \
  --extern "serde_json=$json" --extern "serde_json=${json%.rmeta}.rlib" \
  "${args[@]}" read-native.rs -o read-native
./read-native read-fixture >read-native.log
test "$(wc -l <read-native.log)" = 211

mkdir Parking
cp "$skill"/Parking/{TypesExternal,FunsExternal}.lean Parking/
cp "$skill/Parking.lean" .
python3 -B "$skill/parking.py"
extract Parking \
  --include core::option::_::map_or --include core::convert::num::_::try_from \
  --include core::num::error::TryFromIntError --include core::option::_::take --include proto::message::_::eq -- \
  --crate-type lib --edition 2024 -A dead_code -Dwarnings \
  --extern "proto=$proto" --extern "tokio=$(metadata tokio tokio)" "${args[@]}" parking.rs
translate Parking TypesExternal Types FunsExternal Funs
audit Parking V2.Parking.activity V2.Parking.earliest V2.Parking.defaultBounds V2.Parking.requestAdmitted \
  V2.Parking.sameSchedule V2.Parking.everyFiveMinutes V2.Parking.neverManaged V2.Parking.editFinal \
  V2.Parking.metadataRetry V2.Parking.leastGeneration V2.Parking.writesOnlyReady Parking.defaults \
  Parking.initial Parking.touch Parking.due Parking.poll Parking.interval Parking.periodic Parking.detach \
  Parking.parkIf Parking.Example.marked Parking.admission Parking.sameSchedule Parking.noClockRoom Parking.ended Parking.edits Parking.edit \
  Parking.labelOrAck Parking.beginSave Parking.finalSave Parking.rewritten Parking.captured Parking.overflow \
  Parking.history Parking.retryFinal Parking.Example.running Parking.Example.backwardClock

mkdir Persist
cp "$skill"/Persist/{TypesExternal,FunsExternal}.lean Persist/
cp "$skill"/{Persist,SaveFileProof,SaveTurnProof,SaveCaptureProof}.lean .
python3 "$skill/persist.py"
extract Persist --opaque crate::os --include core::option::_::filter \
  --include core::option::_::map --include core::result::_::map_err -- \
  --crate-type lib --edition 2024 -A dead_code -Dwarnings --extern "proto=$proto" "${args[@]}" persist.rs
translate Persist TypesExternal Types FunsExternal Funs
audit Persist V2.Persist.xdgPriority V2.Persist.emptyFallback V2.Persist.exactMode V2.Persist.restrictiveMask \
  V2.Persist.ordered V2.Persist.admitted V2.Persist.exclusion V2.Persist.transfer V2.Persist.publication \
  V2.Persist.beforeRename V2.Persist.cleanupPreservesPublication V2.Persist.keepNewest V2.Persist.sweepGate \
  V2.Persist.skipNewer V2.Persist.preservesSelected V2.Persist.snapshotUnchanged V2.Persist.generationCrash \
  V2.Persist.metadataCrash V2.Persist.noRollbackAfterSuccess V2.Persist.retainOnFailure V2.Persist.syncFailure \
  V2.Persist.noPruneOnFailure V2.Persist.examples Persist.state Persist.sessions Persist.sync Persist.fresh \
  Persist.remove Persist.prunes Persist.eachEntry Persist.release Persist.acquire Persist.publish Persist.write \
  Persist.rewrite Persist.conflict Persist.start Persist.Example.commit Persist.Example.postRename
audit SaveFileProof V2.SaveCut.stable V2.SaveCut.replace V2.SaveCut.editCut Persist.ordered Persist.history \
  Persist.archive
audit SaveTurnProof V2.SaveCut.heldAfterRetirement V2.SaveCut.editsAtStop V2.SaveCut.staleAfterEdit \
  V2.SaveCut.forcedSave V2.SaveCut.graceAndRetirement SaveTurn.observed \
  V2.SaveCut.recheck V2.SaveCut.afterRewrite SaveTurn.permission SaveTurn.rechecked SaveTurn.begin SaveTurn.erase \
  SaveTurn.rewriteStep SaveTurn.metadata SaveTurn.ready SaveTurn.pair
audit SaveCaptureProof V2.SaveCut.sameCut V2.SaveCut.attempted V2.SaveCut.beforeWrite SaveCapture.rawBytes \
  SaveCapture.returned SaveCapture.ready SaveCapture.requested SaveCapture.noLive SaveCapture.abort \
  SaveCapture.rejected SaveCapture.Example.removed

cp "$skill"/{Withdrawal,CloseEvents,LastViewer,Retirement,WithdrawalExample}.lean .
audit Withdrawal V2.Withdrawal.{after,candidate,left,others,noResize,removed,suppress} \
  Withdrawal.{start,last,rows,withdraw,announcement}
audit CloseEvents Withdrawal.{errorTag,winner,received,settled,resized}
audit LastViewer Withdrawal.{requested,handoff}
audit Retirement V2.Withdrawal.{hidden,other,pendingWrite,rejectedCapture} \
  Withdrawal.{remove,afterRetirement,removedSave,stopping,Example.erase}
audit WithdrawalExample Withdrawal.Example.{single,smallerLeaves}

echo 'import V2.Scoped' > ScopedRules.lean
cp "$skill"/{BatchWire,SnapshotPackets}.lean "$skill"/Scoped{Entry,Batch,Fixture,Start,Loss,Journey,Replace}.lean .
audit ScopedRules V2.Client.Scoped.{writable,offered,applied,decision,observe,replaced,unchanged,join,outcome}
audit BatchWire BatchWire.{ready,offer,outputs}
audit SnapshotPackets BatchWire.transfer
audit ScopedEntry ScopedEntry.{send,again}
audit ScopedBatch ScopedBatch.{pull,Served.state,continueAt}
audit ScopedFixture ScopedFixture.{proxy,valid,connection}
audit ScopedStart ScopedStart.{buffered,transfer}
audit ScopedLoss ScopedLoss.disconnect
audit ScopedJourney ScopedJourney.{online,retained,reconnect,journey}
audit ScopedReplace ScopedReplace.{quiet,stale}

mkdir Recovery
cp "$skill"/Recovery/*.lean Recovery/
cp "$skill/Recovery.lean" .
GHOSTTY_VT_VERSION=$(cat LIB_VERSION) extract Recovery \
  --start-from crate::load --opaque crate::invalid --opaque crate::read_session_json \
  --opaque crate::utf8 --start-from crate::string --include core::str::_::parse -- \
  --crate-name startup --crate-type lib --edition 2024 -A dead_code startup.rs
translate Recovery TypesExternal Types FunsExternal Funs Files Listing Pick
audit Recovery V2.Recovery.canonical V2.Recovery.generationBound V2.Recovery.completePair V2.Recovery.neededLookup \
  V2.Recovery.ordered V2.Recovery.newest V2.Recovery.noCandidate V2.Recovery.lookupFailure \
  V2.Recovery.noFallback V2.Recovery.pruneOther V2.Recovery.noRetry V2.Recovery.rootListing \
  V2.Recovery.listedError V2.Recovery.preserved V2.Recovery.loadedNewest \
  V2.Recovery.Example.aliases V2.Recovery.Example.retry Recovery.borrowBytes Recovery.absence \
  Recovery.directoryName Recovery.completeness Recovery.metadata Recovery.decode \
  Recovery.comparison Recovery.sortEntries ProgramProof.push Recovery.enumeration Recovery.prune \
  Recovery.selection Recovery.perSession Recovery.startupResult Recovery.demandResult \
  Recovery.loadAll Recovery.Example.run Recovery.Example.discardOlder

mkdir Restore
cp "$skill"/Restore/*.lean Restore/
cp "$skill/Restore.lean" .
extract Restore --start-from crate::_::restore --start-from crate::timer \
  --start-from crate::startup --start-from crate::installed::_::gone --include proto::limits::cap \
  --include proto::message::_::eq --include proto::message::_::clone \
  --include core::option::_::clone --include core::option::_::default \
  --include core::option::_::unwrap_or_default -- --crate-name restoring --crate-type lib \
  --edition 2024 -A dead_code --extern "proto=$proto" "${args[@]}" restoring.rs
translate Restore TypesExternal Types FunsExternal Funs Fields
audit Restore V2.Restore.loadedChanges V2.Restore.admitted V2.Restore.removed V2.Restore.status V2.Restore.noTimer \
  V2.Restore.gone V2.Restore.resets V2.Restore.selected V2.Restore.noRecords V2.Restore.ignoresStale \
  Restore.lifecycle Restore.announced Restore.normalized Restore.admission Restore.transfer \
  Restore.installedState Restore.startupOrder Restore.observed
for name in Convert Load Views Session; do
  lean -DwarningAsError=true -o "Restore/$name.olean" "Restore/$name.lean"
done
cp "$skill"/{Restored,RestoreExample}.lean .
lean -DwarningAsError=true -o Restored.olean Restored.lean
audit RestoreExample V2.Restore.bounded V2.Restore.preserved V2.Restore.noProcess \
  Restore.convert_val Restore.pageProjection Restore.commandLoad Restore.rowProjection Restore.loaders \
  Restore.summary Restore.commandView Restore.toProto Restore.commit Restore.installedView Restore.fields \
  Restore.fromDirectory Restore.Example.valid Restore.Example.restored

cp "$skill"/{PublicationTrace,ExitSnapshot,ExitJournal,ExitBatch,ExitSchedule,ExitDelivery,ExitAdmission,ExitSave}.lean .
audit PublicationTrace Publication.Trace.{refineTrace,lateExit}
audit ExitSnapshot ExitSnapshot.{source,capture,witness}
audit ExitJournal Publication.Trace.segment V2.ExitOrder.{absent,beforeTake,order,fresh,race,startup}
audit ExitBatch ExitBatch.retire
audit ExitSchedule ExitSchedule.{explicit,exclusion,refine,payload} ExitBatch.{created,managed,source}
audit ExitDelivery ExitSchedule.{winner,delivery,startup,contenders}
audit ExitAdmission ExitAdmission.{blocked,withdrawal,completion,automatic,busyWake}
audit ExitSave ExitAdmission.{stale,saveCut}

mkdir Sealed
cp "$skill"/Sealed/{TypesExternal,FunsExternal}.lean Sealed/
cp "$skill"/{ExitSeal,OrderActions,ExitChoice,ExitChoiceExample}.lean .
python3 "$skill/ExitSeal.py"
extract Sealed --opaque crate::Rows --start-from crate::open --start-from crate::resize \
  --start-from crate::label --start-from crate::submit --start-from crate::claim --start-from crate::timer \
  --start-from crate::_::remove_attachment --start-from crate::_::ack \
  --start-from crate::_::status --start-from crate::_::cursor \
  --include core::option::_::or --include core::option::_::is_some_and \
  --include core::option::_::clone --include core::tuple::_::ne \
  --include proto::message::_::eq --include proto::message::_::clone -- \
  --crate-name sealed --crate-type lib --edition 2024 -A dead_code --extern "proto=$proto" "${args[@]}" sealed.rs
translate Sealed TypesExternal Types FunsExternal Funs
audit ExitSeal ExitSeal.{observed,inactive,frame,history,captured}
lean -DwarningAsError=true -o OrderActions.olean OrderActions.lean
audit ExitChoice ExitChoice.{choice,substitute,valid,exited,order,observations,follows,resumed,delivery,ended,released}
audit ExitChoiceExample ExitChoice.Example.{endings,loaded,racingClaim}

cp "$skill"/Order{Slot,Map,Ledger,State,Batch,Run,Trace,Example,Connection}.lean .
audit OrderSlot OrderSlot.{initial,page,substitute,advance}
audit OrderMap OrderMap.{read,untouched,install,pipe,upsert,reject,retire}
audit OrderLedger OrderLedger.{empty,grant,pop,raised,track,clearance}
audit OrderState OrderState.{Source.identifier,Source.atStamp,listed,home} \
  OrderState.Valid.{initial,grant,page,consume}
audit OrderBatch OrderBatch.{capture,allocated,callback}
audit OrderRun OrderState.{granted,retired,correct}
audit OrderTrace OrderState.{samples,launch,Trace.refinement,Trace.follows} \
  V2.Summary.{restrict,changed,selected,resume,continuation,removal,exit,afterPage,reversion} \
  V2.Summary.Example.{overlap,pageOnly,laterEdit,stale,endRows,loaded}
audit OrderExample OrderExample.{quiet,overtaken}
cp "$skill/ClaimOrder.lean" .
audit ClaimOrder ClaimOrder.{reserve,inactiveResize,solo,switch,sameGrid,overtake}
cp "$skill"/Summary{Queue,Join,Example}.lean .
audit SummaryQueue SummaryQueue.{Good.step,Stream.step,Stream.opened,Stream.applied,fifoLabels,reading,leading,offered,carries} \
  SummaryQueue.{Applied.connect,Reader.applied,Reader.follows}
audit SummaryJoin SummaryQueue.{Pairs.rows,Logged.step,Reader.logged,selectedKey,Logged.follows,Reader.selected}
audit OrderConnection OrderState.{visited,page,reader}
audit SummaryExample SummaryQueue.delivery SummaryQueue.Example.{ready,answer,send,pageStep,traced,joined}


mkdir IdentityModel
cp "$skill"/IdentityModel/{TypesExternal,FunsExternal}.lean IdentityModel/
cp "$skill/IdentityProof.lean" .
python3 "$skill/identity.py"
extract IdentityModel --start-from crate::boot --start-from crate::issue \
  --start-from crate::terminal --start-from crate::install -- \
  --crate-type lib --edition 2024 -A dead_code identity.rs
translate IdentityModel TypesExternal Types FunsExternal Funs
audit IdentityProof V2.Identity.{spelling,nonreuse,restart,separate,continued,malformed,repeated} \
  IdentityProof.{boot,issued,terminal,history,welcome,foreign,install,replay,recovered,bounds,create,run} \
  IdentityProof.Example.{valid,pipe,watched,afterRestore}
cp "$skill/IdentityRestore.lean" .
audit IdentityRestore IdentityProof.selected IdentityProof.registered IdentityProof.sameDirectory \
  IdentityProof.afterStartup IdentityProof.Example.createAfterStartup

cp "$skill"/{RestartProof,RestartExample}.lean .
lean -DwarningAsError=true -o RestartProof.olean RestartProof.lean
audit RestartExample V2.Restart.renamed V2.Restart.recoverRetained V2.Restart.restartArchive \
  Restart.install Restart.roundTrip Restart.Example.restart

cp "$skill/ShutdownGateProof.lean" .
audit ShutdownGateProof V2.ShutdownGate.{authority,priority,shutdown,channel,remove,metadata,pending,overlap} \
  ShutdownGateProof.{raw,observed,tracking,create,run,removal,edit,label,prior,guarded,target,outstanding,Example.held}

cp -R "$skill/Signals" .
cp "$skill/Signals.lean" .
extract Signals \
  --start-from crate::signal_by_name --start-from crate::exit_of --start-from crate::SIGNALS \
  --start-from crate::signal --start-from crate::signal_command \
  --opaque crate::os --include libc --include core::option::_::branch \
  --include core::option::_::and_then \
  --start-from crate::dispatch --start-from crate::supervise --start-from crate::resolve \
  --start-from crate::linux_pids --start-from crate::linux_holders \
  --start-from crate::darwin_pids --start-from crate::darwin_holders -- \
  --crate-name signals --crate-type lib --edition 2024 -A dead_code --extern "proto=$proto" \
  --extern "libc=$(metadata libc tokio)" --extern "rustix=$(metadata rustix rustix)" "${args[@]}" signals.rs
translate Signals TypesExternal Types FunsExternal Funs Holders
audit Signals V2.Signals.{roundTrip,eligibility,existingGroup,everyHolder,fallback,noSuccess,badName,boundary} \
  V2.Signals.{readyWins,escalation,cleanup,stoppedExit,selected,completeOnly,separate,responses} \
  SignalProof.{compareBytes,linuxPids,linked,linuxHolders,darwinPids,darwinFiles,darwinHolders} \
  SignalProof.{table,byName,named,byNumber,reap,supervisor,attempt,route,groupStep,command} \
  SignalProof.{send,dispatchObserved,dispatches,routeWhen,linuxRoute,darwinRoute,Example.holderAccepted}

mkdir Child
cp "$skill"/Child/{TypesExternal,FunsExternal}.lean Child/
cp "$skill"/{ChildProof.lean,ChildVectors.lean,verify-child.rs} .
jiff=$(metadata jiff jiff)
extract Child --start-from crate::leader --start-from crate::start --start-from crate::clear --start-from crate::_::finish \
  --include proto::message::_::clone -- \
  --crate-type lib --edition 2024 -Dwarnings --extern "proto=$proto" --extern "tokio=$(metadata tokio tokio)" \
  --extern "jiff=$jiff" --extern "rustix=$(metadata rustix rustix)" "${args[@]}" child.rs
translate Child TypesExternal Types FunsExternal Funs
audit ChildProof V2.ChildClock.formatted V2.ChildClock.calendar V2.ChildClock.beforeEOF \
  V2.ChildClock.code V2.ChildClock.signal V2.ChildClock.accurate V2.ChildClock.decimals V2.ChildClock.noStatus \
  ChildProof.display ChildProof.spawn ChildProof.missing ChildProof.leader ChildProof.rejected \
  ChildProof.cleared ChildProof.finished \
  ChildProof.reader ChildProof.waited ChildProof.history ChildProof.Example.inspect
rustc --edition 2024 -Dwarnings --extern "jiff=$jiff" --extern "jiff=${jiff%.rmeta}.rlib" "${args[@]}" verify-child.rs
lean -DwarningAsError=true --run ChildVectors.lean "$(./verify-child sample)" | ./verify-child

cp "$skill/SignalTurn.lean" .
audit SignalTurn SignalProof.hangup SignalProof.completed

cp -R "$skill/Direct" .
cp "$skill"/{DirectOrder,Locked,SenderJoin}.lean .
GHOSTTY_VT_VERSION=$(cat LIB_VERSION) rustc --edition 2024 -Dwarnings --crate-type lib \
  --crate-name ghostty_vt_sys -Zalways-encode-mir ghostty-sys.rs
extract Direct --include core::hint::must_use --include ghostty_vt_sys::bindings::GHOSTTY_MODS_SHIFT \
  --include ghostty_vt_sys::bindings::GHOSTTY_MODS_CTRL --include ghostty_vt_sys::bindings::GHOSTTY_MODS_ALT \
  --include ghostty_vt_sys::bindings::GHOSTTY_MODS_SUPER \
  --start-from crate::keyboard::A --include ghostty_vt_sys::bindings::GHOSTTY_KEY_A \
  --start-from crate::payload --start-from crate::prepare \
  --start-from crate::keyboard::_::modifier --start-from crate::keyboard::_::character --start-from crate::keyboard::_::textless \
  --opaque crate::Engine --opaque crate::KeyEncoder --opaque crate::encode_paste \
  --opaque crate::_::mode --opaque crate::_::new --opaque crate::_::encode \
  --opaque crate::Table --opaque crate::_::parse --opaque crate::_::decode \
  --opaque proto::message::SendWait -- --crate-type lib --edition 2024 -A dead_code \
  --extern "proto=$proto" --extern ghostty_vt_sys=libghostty_vt_sys.rlib "${args[@]}" direct.rs
translate Direct TypesExternal Types FunsExternal Funs
audit DirectOrder V2.Send.repeated SendProof.{parse,each,collected,parse_length,chooseKeys,unknown,fields,input} \
  SendProof.{shift,textless,character,order,modifier}
audit Locked SendProof.{batch,encode,bytesExact,ready,encoderFields,requestedFields,resultFields}
audit SenderJoin V2.Send.{pasteLength,bytesMode,embeddedEnd} SendProof.{offered,pasted,twoPresses}
cp "$skill"/{KeyVectors.lean,verify-keys.rs} .
rustc --edition 2024 -Dwarnings --extern ghostty_vt_sys=libghostty_vt_sys.rlib \
  --extern "serde_json=$json" --extern "serde_json=${json%.rmeta}.rlib" "${args[@]}" verify-keys.rs
lean -DwarningAsError=true --run KeyVectors.lean | ./verify-keys

cp "$skill"/{Operation,Dispatch*,CallErrors}.lean .
audit Operation Operation.{selected,parse}
audit Dispatch V2.Dispatch.{subscription,rejected,scheduling,permitted} Operation.branches
audit DispatchParse Operation.{interpreted,rejected}
audit DispatchEntry Operation.path
audit CallErrors V2.Dispatch.{listedSource,unlistedFailure,failureAdvertised,offerAdvertised,scopedDescribe} \
  Operation.{calls,issued,describe,replyCoverage}
audit DispatchTerminal Operation.select
audit DispatchPacket Operation.offered
audit DispatchReach Operation.{now,visible,complete}
audit DispatchRaw Operation.{readRoute,readSent,readArgs,readCoverage,readFailure} Budget.Example.rawBoundary
audit DispatchDeferred Operation.{completion,later}
audit DispatchEnvelope Operation.envelope
audit DispatchRegistration Operation.subscribe
audit DispatchReadClass Operation.{listed,inspected}
audit DispatchClaims Operation.{cancel,cancelTarget,readers,registeredCompletion}
source "$skill/Codec/check.sh"
(
  raw=()
  for dep in proto serde_json serde schemars; do
    path=$(metadata "$dep" codec)
    raw+=(-L "dependency=${path%/*}" --extern "$dep=$path" --extern "$dep=${path%.rmeta}.rlib")
  done
  rustc --edition 2024 -Dwarnings --crate-name read_native --cfg native_raw \
    "${raw[@]}" "${args[@]}" read-native.rs -o read-raw
  ./read-raw read-raw-fixture >read-raw.log
  cmp read-native.log read-raw.log
)
audit CodecNumber JsonNumber.observe Member.number
audit CodecMember Codec.{cons,signed,unsigned,text,optional,firstKey,rest}
audit CodecSingle V2.Param.{cancelTarget,describeAll,describeOne} Codec.{cancelKey,describeKey,single,cancelSpec,describeSpec}
audit CodecInput Codec.{session,projected}
audit CodecVisit V2.Param.{flatCoverage,take,head,invalid,absentLeft,absent} Codec.{visitor,optionalUnsigned,optionalText}
audit CodecFlat Codec.{sessionSpec,listSpec,annotations,subscribeSpec,detachSpec,followSpec}
audit CodecFields Codec.Flat.{decoded,parsed}
audit CodecWindowCore V2.Param.{session,after,maximum,unknown,done} Codec.windowSpec
audit CodecWindow Codec.{tailSpec,recordSpec}
audit CodecWrite Producer.{flag,request,describe,reply,label,failure,emptyBody,startedBody,tailBody}
audit CodecExample Producer.{cancel,query,wrap,answer,reject} Codec.{target,witness}
audit CodecWriter Codec.{rejectionWriter,replyWriter}
audit CodecResult Producer.{offer,errorFrame,empty,started,tail}
audit CodecIssued Codec.{classified,malformed,invalid,valid,issued}
audit CodecNamed CatalogQuery.{predicate,firstMatch,matched,carry,sender,nullInput,hit,issued}
audit CodecWitness Codec.Example.{won,malformed}
audit DispatchSignal Operation.{signal,hangup}

mkdir InboxWidth Inbox
cp "$skill"/Inbox/{TypesExternal,FunsExternal}.lean Inbox/
cp "$skill/InboxProof.lean" .
inbox=(--crate-type lib --edition 2024 -A dead_code -Dwarnings --extern "proto=$proto"
       --extern "tokio=$(metadata tokio tokio)" "${args[@]}" inbox.rs)
extract InboxWidth --start-from crate::event_width --start-from crate::wire_width --start-from crate::outgoing \
  --start-from crate::width --start-from crate::bound --consts values -- "${inbox[@]}"
translate InboxWidth Types Funs
extract Inbox --start-from crate::_::send_frame --opaque crate::_::ended --opaque crate::end_routes \
  --opaque crate::Visits --start-from crate::_::send --start-from crate::_::end --opaque crate::post \
  --opaque crate::Posts --opaque crate::Frame --include core::option::_::and_then -- "${inbox[@]}"
translate Inbox TypesExternal Types FunsExternal Funs
audit InboxProof V2.Inbox.{full,over,exactFit,bounded,localLoss} \
  InboxProof.{layout,convert,wide,finish,replyFields,send,transmit,attempted,closedRoute} \
  Pressure.{earlier,refused,recovery} InboxProof.nonterminal

mkdir ClientStep
cp "$skill"/ClientStep/{TypesExternal,FunsExternal}.lean ClientStep/
cp "$skill"/{ClientReply,ClientLoss}.lean .
extract ClientStep --include proto::message::ACTIVE_SIZE --start-from crate::initial --start-from crate::again --opaque crate::_::offer --include core::bool::_::then_some \
  --start-from crate::_::new --start-from crate::_::open --start-from crate::_::ended --start-from crate::_::attached \
  --opaque crate::Factory --opaque crate::_::with_handler --opaque crate::_::set_max_continuation_bytes \
  --include proto::message::_::clone --include proto::limits::cap \
  --start-from crate::_::history --opaque crate::Reader --opaque crate::_::push \
  --opaque crate::_::ready_available --opaque crate::_::ready --opaque crate::_::drain \
  --start-from crate::_::dispatch_held --opaque crate::status --include proto::frame::_::eq \
  --start-from crate::_::stream --start-from crate::following --start-from crate::_::handle --start-from crate::_::apply \
  --opaque crate::_::gap --opaque crate::_::closed --opaque crate::_::errormessage --include proto::message::_::eq \
  --opaque crate::keeps_attachment --opaque crate::Console --opaque crate::_::write_all --opaque crate::_::flush \
  --opaque crate::_::resized --opaque crate::_::exited --opaque proto::frame::parse_output \
  --opaque crate::Decode --opaque crate::_::vt_write --opaque crate::_::resize \
  --opaque crate::observe --opaque crate::Calls --opaque crate::Terminal \
  --opaque proto::message::Session --opaque proto::message::Exit \
  --include core::hint::must_use -- \
  --crate-type lib --edition 2024 -A dead_code -Dwarnings --extern "proto=$proto" "${args[@]}" client_step.rs
translate ClientStep TypesExternal Types FunsExternal Funs
audit ClientReply V2.Client.{retained,retry,stable,discarded} ClientReply.{codes,reasons,deliver,ended,writes,closed,gap,refusal} \
  ClientReply.{fields,stop,opening,applied,malformed,observed,discarded}
audit ClientLoss ClientReply.{recovered,lostEarlier,Example.responses}
cp "$skill"/{Receive,ClientTurn}.lean .
audit Receive NativeReceive.{marker,exit,malformed,desync,terminal,writeback,size,idle,short,offset,absent,output}
audit ClientTurn V2.Client.{follows,failedResize} NativeReceive.{raw,resizeTurn,exitTurn,outputTurn}

cp "$skill"/{DrainHeld,HeldRun,HeldBridge}.lean .
audit DrainHeld V2.Client.{stopped,terminalTail,spent,tracks,playable,progress} NativeReceive.{pass,inactive,decoded,reflects,one}
audit HeldRun NativeReceive.{bodies,sequence,transfer,replay,aligned,accepted}
audit HeldBridge NativeReceive.{copied,delivered}

cp "$skill"/Screen.lean .
audit Screen V2.Client.Screen.{early,signal,split} Screen.{found,fields,hidden,history,signal,outside,requested,early}

cp "$skill"/{Handshake,Reopen}.lean .
audit Handshake V2.Client.Handshake.{restart,eligible,resume,zero} \
  Handshake.{advertisedSize,projection,initial,offered,welcome,updated,resume,failed,snapshot}
audit Reopen Handshake.{gate,retention,afterHeld,discarded,terminal,keep,submitted,wire,linked,recovery}

cp "$skill/Interleave.lean" .
audit Interleave NativeReceive.{immediate,interleaved,Example.early,Example.resumed,Example.rejected}
cp "$skill/Echo.lean" .
audit Echo Handshake.echo
cp "$skill"/{ResumedBatch,NativeBatch,NativeReconnect,NativeOutput,NativeExample}.lean .
audit ResumedBatch ResumedBatch.{send,pending}
audit NativeBatch NativeBatch.{decoded,roomFor,receive}
audit NativeReconnect NativeReconnect.retained
audit NativeOutput NativeBatch.output
audit NativeExample NativeReconnect.Example.replay
cp "$skill"/{HeldPrefix,HeldQueue,HeldReplay}.lean .
audit HeldPrefix HeldPrefix.{aligned,partition,prefixRun,prepare}
audit HeldQueue HeldQueue.enqueue
audit HeldReplay HeldReplay.{outcome,receive}

cp -R "$skill/BudgetReader" .
cp "$skill/ReaderBudget.lean" .
extract BudgetReader --start-from crate::_::step_next --start-from crate::_::begin_scrollback_budget \
  --start-from crate::_::restore_scrollback_budget --start-from crate::_::initial \
  --start-from crate::_::adopted --start-from crate::_::drained \
  --start-from crate::_::next_page --start-from crate::_::into_terminal \
  --include ghostty_vt_sys::bindings::GHOSTTY_SUCCESS \
  --include ghostty_vt_sys::bindings::GHOSTTY_OUT_OF_MEMORY \
  --include ghostty_vt_sys::bindings::GHOSTTY_INVALID_VALUE \
  --include ghostty_vt_sys::bindings::GHOSTTY_OUT_OF_SPACE \
  --include ghostty_vt_sys::bindings::GHOSTTY_NO_VALUE \
  --include ghostty_vt_sys::bindings::GHOSTTY_IO_ERROR \
  --include ghostty_vt_sys::bindings::GHOSTTY_LIMIT_EXCEEDED \
  --include ghostty_vt_sys::bindings::GHOSTTY_REJECTED -- \
  --crate-type lib --edition 2024 -A dead_code -Dwarnings --extern ghostty_vt_sys=libghostty_vt_sys.rlib reader.rs
translate BudgetReader Types FunsExternal Funs
audit ReaderBudget V2.RestoreBudget.{positive,unchanged,least,bounded,interleaved,examples} \
  ReaderBudget.{codes,initial,beginBudget,releaseBudget,step,opened,chargedStep} \
  ReaderBudget.{finishedBudget,page,transfer,once,decoded,completed,adopted,drained,setterFailed,sample}

cp -R "$skill/Query" .
cp "$skill"/{QueryProof.lean,QueryVectors.lean,verify-colors.rs} .
python3 "$skill/query.py"
extract Query --start-from crate::color_scheme_report --opaque crate::encode --opaque crate::Encoder \
  --opaque crate::get --start-from crate::report --start-from crate::_::raw \
  --start-from crate::default_color --start-from crate::_::color_scheme --start-from crate::_::size \
  --start-from crate::_::write_pty --start-from crate::_::flush_effects \
  --opaque crate::_::below --opaque crate::Shades --opaque crate::Ticket --opaque crate::Code \
  --opaque crate::Port --opaque crate::Seen --opaque crate::_::push_input --include core::option::_::map \
  --include ghostty_vt_sys::bindings::GHOSTTY_COLOR_SCHEME_LIGHT \
  --include ghostty_vt_sys::bindings::GHOSTTY_COLOR_SCHEME_DARK -- \
  --crate-type lib --edition 2024 -A dead_code -Dwarnings --extern ghostty_vt_sys=libghostty_vt_sys.rlib query.rs
translate Query TypesExternal Types FunsExternal Funs
audit QueryProof V2.Queries.{complete,noRead,floorHigh,separate} \
  QueryProof.{fields,defaults,report,raw,encoded,selected,append,parked,quiet,offered,callbacks}
rustc --edition 2024 -Dwarnings -O verify-colors.rs
lean -DwarningAsError=true --run QueryVectors.lean | ./verify-colors

cp -R "$skill/Palette" .
cp "$skill"/{PaletteProof,ProfileTurn,ProfileReport}.lean .
python3 "$skill/palette.py"
extract Palette --start-from crate::_::set_profile --opaque crate::Rgb --include core::option::_::unwrap_or \
  --opaque crate::Keep --opaque crate::Channels --opaque crate::Driver --opaque crate::Port --opaque crate::Code \
  --opaque crate::Done --opaque crate::Error --opaque crate::Parse --opaque crate::_::push_input --opaque crate::_::mode \
  --opaque crate::_::set_color --opaque crate::_::scheme_answer --opaque crate::parse_rgb --opaque crate::default_color \
  --opaque crate::color_scheme_report --include core::option::_::and_then --include core::option::_::map -- \
  --crate-type lib --edition 2024 -A dead_code -Dwarnings --extern "proto=$proto" "${args[@]}" palette.rs
translate Palette TypesExternal Types FunsExternal Funs
audit PaletteProof V2.Queries.{changed,cleared,unchanged} PaletteProof.{fallback,three,current,updates}
audit ProfileTurn PaletteProof.{raw,fields,defaults,attempted,parked,live,idle,pushed}

cp -R "$skill/Rgb" .
cp "$skill"/{RGBProof.lean,HexVectors.lean,verify-rgb.rs} .
python3 "$skill/rgb.py"
extract Rgb --opaque crate::strip --opaque crate::slice --start-from crate::parse_rgb -- \
  --crate-type lib --edition 2024 -Dwarnings rgb.rs
translate Rgb TypesExternal Types FunsExternal Funs
audit RGBProof V2.Hex.{accepted,tolerance} RGBProof.{fields,parse,matched,strict,values,turn}
audit ProfileReport V2.Queries.{replace,omitted} PaletteProof.{queried,reportCall,viewport,consecutive,silent,cleared,resume}
rustc --edition 2024 -Dwarnings verify-rgb.rs
lean -DwarningAsError=true --run HexVectors.lean | ./verify-rgb

cp -R "$skill/Departure" .
cp "$skill"/{Outgoing,Begin}.lean .
python3 "$skill/departure.py"
extract Departure --start-from crate::_::begin --start-from crate::_::open \
  --opaque crate::Object --opaque crate::Sender --opaque crate::Receiver --opaque crate::ReplySender --opaque crate::Response \
  --opaque crate::request --opaque crate::attached --opaque proto::message::Open \
  --opaque crate::_::at_lock --opaque crate::_::occupied --opaque crate::_::register --opaque crate::_::channel \
  --opaque crate::_::allocate --opaque crate::_::reply_pair --opaque crate::_::insert --opaque crate::_::remove \
  --start-from crate::_::send --start-from crate::_::send_json \
  --opaque crate::Body --opaque crate::Env --opaque crate::Sent --opaque crate::_::serialize \
  --opaque crate::_::ended --opaque crate::_::send_frame --opaque crate::encode_json_frame \
  --opaque crate::encode_frame --opaque proto::message::Peer --include proto::limits::cap \
  --include proto::frame::_::eq -- \
  --crate-type lib --edition 2024 -A dead_code -Dwarnings --extern "proto=$proto" "${args[@]}" departure.rs
translate Departure TypesExternal Types FunsExternal Funs
audit Outgoing V2.Client.Outgoing.{bounds,routed,exact,available,cleanup} \
  Outgoing.{fields,raw,bypass,request,rejected,sent,observation,checked}
audit Begin Outgoing.{budget,registration,claimed,login,begin,order,submit,method,unavailable}
cp "$skill/OutboxProof.lean" .
audit OutboxProof V2.Client.Outbox.{canceled,race,pressure} \
  OutboxProof.{dimensions,queue,send,effect,checked,registered,interrupted,prior,full,refused,Example.stoppedOpen,Example.boundary}

cp -R "$skill/Terminate" .
cp "$skill/TerminateProof.lean" .
extract Terminate --start-from crate::end_routes --opaque crate::Port --opaque crate::Frame \
  --opaque crate::Log --opaque crate::Encode --opaque crate::Channels --opaque crate::Pending \
  --opaque crate::_::drain_all --opaque crate::_::clear --opaque crate::_::end --opaque crate::loss_frame \
  -- --crate-type lib --edition 2024 -A dead_code -Dwarnings terminate.rs
translate Terminate TypesExternal Types FunsExternal Funs
audit TerminateProof V2.Client.Termination.{winner,once,attempted} \
  TerminateProof.{frame,count,loop,already,drain,turn,repeatStop,reasonFields,tableFields,pressure,raced}
cp "$skill/WeakProof.lean" .
audit WeakProof V2.Client.CloseOffer.{exact,attempted} \
  WeakProof.{upgraded,encoded,charged,accepted,close,result}

cp -R "$skill/Arrival" .
cp "$skill/ArrivalProof.lean" .
extract Arrival --start-from crate::route --start-from crate::events --opaque crate::Pair --opaque crate::Decode \
  --opaque crate::Remaining --opaque crate::Port --opaque crate::Posted --opaque crate::Log \
  --opaque crate::Endpoint --opaque crate::_::complete --opaque crate::_::remove --opaque crate::_::post \
  --opaque crate::_::reply --opaque crate::_::event --opaque crate::_::error --opaque crate::channel \
  --opaque proto::message::Numbered --opaque proto::message::ErrorCode --opaque serde_json::value::Value \
  --include proto::frame::HEADER_LEN -- --crate-type lib --edition 2024 -A dead_code -Dwarnings \
  --extern "proto=$proto" --extern "serde_json=$json" "${args[@]}" arrival.rs
translate Arrival TypesExternal Types FunsExternal Funs
audit ArrivalProof V2.Client.Arrival.{ignored,once,addressed,dropped,localLoss} \
  ArrivalProof.{dimensions,subscribe,stopped,other,reply,error,routedError,ignored,duplicate,event,replaced,eventFields,overflow} \
  ArrivalProof.{callback,matched,failure,limit,exact}

cp -R "$skill/Settle" .
cp "$skill/SettlementProof.lean" .
extract Settle --start-from crate::_::call --opaque crate::ErrorMessage --opaque crate::Receiver \
  --opaque crate::Object --opaque crate::Initial --opaque crate::Connection --opaque crate::Value \
  --opaque crate::Typed --opaque crate::_::begin --opaque crate::_::awaited --opaque crate::_::ended \
  --opaque crate::_::typed -- --crate-type lib --edition 2024 -A dead_code -Dwarnings settle.rs
translate Settle TypesExternal Types FunsExternal Funs
audit SettlementProof V2.Client.Settlement.{delivered,missing,parsed} \
  SettlementProof.{finish,request,decoded,call,received,rejected,noSender,submitted,early,physical}

cp -R "$skill/CliLink" .
cp "$skill/CliLinkProof.lean" .
extract CliLink --start-from crate::start --start-from crate::delay --opaque core::time::Duration --start-from crate::next --start-from crate::retry --start-from crate::keyboard \
  --start-from crate::after --opaque crate::activity::Activity --opaque crate::activity::_::typed --opaque crate::activity::_::default \
  --opaque crate::Observation --opaque crate::Opening --opaque crate::active_size --opaque proto::message::Welcome --include proto::message::_::eq --include proto::frame::_::eq \
  --include core::option::_::get_or_insert --include core::bool::_::then_some \
  --start-from crate::resize --opaque crate::History --opaque proto::message::ErrorCode --opaque proto::message::Profile --opaque crate::Connecting --opaque crate::Receiver \
  --opaque crate::_::send --opaque crate::_::send_json --opaque crate::_::paint --opaque crate::open --start-from crate::turn \
  -- --crate-type lib --edition 2024 -A dead_code -Dwarnings --extern "proto=$proto" "${args[@]}" cli_link.rs
translate CliLink TypesExternal Types FunsExternal Funs
audit CliLinkProof V2.Client.CliLink.{takeover,restart,outcomes,suppressed,again,ceiling,phases} \
  CliLinkProof.{lost,reconnects,refused,connected,started,retry,detach,input,inputCount,resized,measured,report,viewportCount,attached,accepted,otherFrame,sameLink,firstOnly,recovery,opening,desync,rawInput,windowChange,delay,turn,failedConnect,failedOpen}

cp -R "$skill/Greeting" .
cp "$skill/GreetingProof.lean" .
extract Greeting --start-from crate::poll --start-from crate::start --start-from crate::hello --start-from crate::refill --start-from crate::capacity --opaque crate::_::push \
  --opaque crate::Decoder --opaque crate::WireError --opaque crate::Parser --opaque crate::Writer --opaque crate::Encoder \
  --opaque crate::_::next_frame --opaque crate::_::welcome --opaque crate::_::error \
  --opaque crate::_::write_all --opaque crate::_::flush --opaque crate::encode_json_frame \
  --opaque proto::message::Welcome --opaque proto::message::ErrorMessage --include proto::VERSION --include proto::limits::MIB \
  --include '{impl core::default::Default for proto::limits::Limits}::default' \
  -- --crate-type lib --edition 2024 -A dead_code -Dwarnings --extern "proto=$proto" "${args[@]}" greeting.rs
translate Greeting TypesExternal Types FunsExternal Funs
audit GreetingProof V2.Client.Greeting.{accepts,notChecked,noFlush} \
  GreetingProof.{hello,transmit,defaults,poll,tags,fields,welcome,continued,helloFields,refillSize,ended,advance,pending}

cp "$skill"/{ResumeProof,NegotiationProof}.lean .
audit ResumeProof V2.Client.Reopening.wrongOffset ResumeProof.{linkLoss,wrongOffset,tooSlow}
audit NegotiationProof V2.Client.Reopening.decision NegotiationProof.{refused,unrelated,exchange}

cp -R "$skill/Pump" .
cp "$skill/PumpProof.lean" .
extract Pump --start-from crate::write --start-from crate::receive --start-from crate::finish_read \
  --start-from crate::finish_write --opaque crate::Decoder --opaque crate::WireError --opaque crate::Writer \
  --opaque crate::RoutingError --opaque crate::Routes --opaque crate::Calls --opaque crate::route \
  --opaque crate::_::push --opaque crate::_::next_frame --opaque crate::_::write_all --opaque crate::_::flush \
  --opaque crate::end_routes --opaque crate::_::shutdown --opaque proto::frame::Header \
  -- --crate-type lib --edition 2024 -A dead_code -Dwarnings --extern "proto=$proto" "${args[@]}" pump.rs
translate Pump TypesExternal Types FunsExternal Funs
audit PumpProof V2.Client.Pump.{buffered,finished} \
  PumpProof.{writer,canceled,finish,stopped,routed,malformed,needRead,extend,reader,selected,pressure}

cp -R "$skill/Outer" .
cp "$skill/OuterProof.lean" .
extract Outer --start-from crate::_::filter --start-from crate::_::expects_string \
  --start-from crate::_::write_pty --start-from crate::_::size --start-from crate::_::color_scheme \
  --opaque crate::Sensor --opaque crate::_::scan --opaque crate::_::shape --opaque crate::_::time --opaque std::time::Instant --opaque core::time::Duration \
  -- --crate-type lib --edition 2024 -A dead_code -Dwarnings outer.rs
translate Outer TypesExternal Types FunsExternal Funs
audit OuterProof V2.Client.Outer.{once,delayed,filteredSize} \
  OuterProof.{arm,callbacks,expire,equal,position,expects,applyFilter,bypass,sending,learn,responses}

cp -R "$skill/KeyScan" .
cp "$skill"/{KeyScanProof.lean,KeyScanJoin.lean,KeyScanVectors.lean,verify-scan.rs} .
extract KeyScan --start-from crate::Shell::split -- \
  --crate-type lib --edition 2024 -Dwarnings key_scan.rs
translate KeyScan TypesExternal Types FunsExternal Funs
audit KeyScanProof V2.Client.KeyScan.{progress,boundaries} KeyScanProof.{csiLoop,stringLoop,plain,classify}
audit KeyScanJoin V2.Client.KeyScan.{conserve,noPending,unique} KeyScanProof.{sensorCall,scanned,filterInput,learned,cursorAnswer}
rustc --edition 2024 -Dwarnings verify-scan.rs
lean -DwarningAsError=true --run KeyScanVectors.lean | ./verify-scan

cp -R "$skill/KeyShape" .
cp "$skill"/{KeyShapeProof.lean,KeyShapeVectors.lean,verify-shape.rs} .
extract KeyShape --start-from crate::shape -- \
  --crate-type lib --edition 2024 -Dwarnings key_shape.rs
translate KeyShape Types FunsExternal Funs
audit KeyShapeProof V2.Client.KeyShape.signatures \
  KeyShapeProof.{intermediates,number,skip,tag,recognizeShape,observed,partition,filtering,arming,cursor,typedFirst}
rustc --edition 2024 -Dwarnings verify-shape.rs
lean -DwarningAsError=true --run KeyShapeVectors.lean | ./verify-shape

cp "$skill"/{KeyPrefixProof.lean,KeyDrainProof.lean,KeyPrefixVectors.lean,raw-key-input.rs,verify-prefix.rs} .
audit KeyPrefixProof V2.Client.KeyPrefix.{bounded,widths,fits,lossless,firstWait,flushAll} \
  KeyPrefixProof.{search,withheld,walk,complete}
audit KeyDrainProof KeyDrainProof.{collectAll,drainBytes,allBytes,drainInput,twoReads,receive}
rustc --edition 2024 -Dwarnings verify-prefix.rs
lean -DwarningAsError=true --run KeyPrefixVectors.lean | ./verify-prefix

cp -R "$skill/KeyEvent" .
cp "$skill"/{KeyEventProof.lean,KeyEventVectors.lean,verify-events.rs} .
extract KeyEvent --start-from crate::kitty_key --start-from crate::kitty_release \
  --opaque crate::Parts --opaque crate::split --opaque crate::_::next -- \
  --crate-type lib --edition 2024 -Dwarnings key_event.rs
translate KeyEvent TypesExternal Types FunsExternal Funs
audit KeyEventProof V2.Client.KeyEvent.{examples,disjoint} \
  KeyEventProof.{fieldAt,number,introducer,terminator,maskValue,parsed,classified}
rustc --edition 2024 -Dwarnings verify-events.rs
lean -DwarningAsError=true --run KeyEventVectors.lean | ./verify-events

cp -R "$skill/KeyRoute" .
cp "$skill"/{KeyRouteProof.lean,KeyRouteJoin.lean,KeyRouteVectors.lean,verify-route.rs} .
extract KeyRoute --start-from crate::Shell::route --opaque crate::vt::scan \
  --opaque crate::vt::kitty_key --opaque crate::vt::kitty_release --mir built -- \
  --crate-type lib --edition 2024 -Dwarnings key_route.rs
translate KeyRoute Types FunsExternal Funs
audit KeyRouteProof V2.Client.KeyRoute.{advances,examples} \
  KeyRouteProof.{codepoint,observed,armed,walk,process}
rustc --edition 2024 -Dwarnings verify-route.rs
lean -DwarningAsError=true --run KeyRouteVectors.lean | ./verify-route

cp -R "$skill/ActivityModel" .
cp "$skill"/{Activity*.lean,verify-activity.rs} .
python3 "$skill/activity.py"
extract ActivityModel --start-from crate::activity::_::typed --start-from crate::activity::_::feed \
  --start-from crate::initial --opaque crate::vt::scan --opaque crate::vt::kitty_key --include crate::vt::_::eq -- \
  --crate-type lib --edition 2024 -A dead_code -Dwarnings sizing.rs
translate ActivityModel Types FunsExternal Funs
audit ActivityProof V2.Client.Activity.{splitAtRead,params,ordinary,functionalRelease,kittyRelease,cursor,reaches,restart,pasteBody,response,strings,focus,ambiguity,paste,sgr,x10,ss3,examples} \
  ActivityProof.{start,one,fold,batch}
python3 "$skill/activity_parts.py"
audit ActivityParts ActivityProof.original
audit ActivityGuards ActivityProof.{tests,head,lengthEq,prefixGuards,singleGuards,pasteGuards,lastGuards,shortGuard,cut}
audit ActivityKey ActivityProof.{keys,safe,typedBatch,partition,history,witnesses}
audit ActivityJoin ActivityProof.{classifier,keyboardChoice}
audit KeyRouteJoin KeyRouteProof.{offer,noTerminal,receive,lateCursor}
rustc --edition 2024 -Dwarnings verify-activity.rs
lean -DwarningAsError=true --run ActivityVectors.lean batches | ./verify-activity batches
./verify-activity vectors > activity-cases
lean -DwarningAsError=true --run ActivityVectors.lean | ./verify-activity

for source in "$skill"/*.lean; do
  file=${source##*/}
  if [[ ! -s ${file%.lean}.olean ]] && ! grep -q '^def main ' "$source"; then
    echo "Missing compiled module for $file" >&2
    exit 1
  fi
done
{
  modules=(*.olean)
  printf 'import %s\n' "${modules[@]%.olean}" | LC_ALL=C sort
  cat <<'LEAN'
run_cmd do
  let env ← Lean.getEnv
  let root ← IO.currentDir
  for file in ← root.walkDir do
    if file.extension == some "olean" then
      let mod ← Lean.moduleNameOfFileName file (some root)
      unless (env.getModuleIdx? mod).isSome do Lean.logError s!"Joint import missed {mod}"
LEAN
} | lean -DwarningAsError=true --stdin

cmp ghostty-lib.rs "$repo/crates/ghostty-vt/src/lib.rs"
cmp ghostty-build.rs "$repo/crates/ghostty-vt-sys/build.rs"
cmp ghostty-sys.rs "$repo/crates/ghostty-vt-sys/src/lib.rs"
cmp bindings.rs "$repo/crates/ghostty-vt-sys/src/bindings.rs"
cmp keys.rs "$repo/crates/ghostty-vt/src/keys.rs"
cmp LIB_VERSION "$repo/vendor/libghostty-vt/LIB_VERSION"
cmp native.rs "$repo/crates/ghostty-vt/src/snapshot.rs"
cmp attachment.rs "$repo/crates/client/src/attachment.rs"
cmp connection.rs "$repo/crates/client/src/connection.rs"
cmp expect.rs "$repo/crates/client/src/expect.rs"
cmp outer_vt.rs "$repo/crates/client/src/vt.rs"
cmp queue.rs "$repo/crates/client/src/queue.rs"
cmp control.rs "$repo/crates/server/src/control.rs"
cmp cli-main.rs "$repo/crates/clankermux/src/main.rs"
cmp cli-attach.rs "$repo/crates/clankermux/src/attach.rs"
cmp cli-activity.rs "$repo/crates/clankermux/src/attach/activity.rs"
cmp server-lib.rs "$repo/crates/server/src/lib.rs"
cmp server-pty.rs "$repo/crates/server/src/pty.rs"
cmp server-connection.rs "$repo/crates/server/src/connection.rs"
cmp ws.rs "$repo/crates/server/src/ws.rs"
cmp server-read.rs "$repo/crates/server/src/read.rs"
cmp log.rs "$repo/crates/server/src/log.rs"
cmp runner.rs "$repo/crates/server/src/registry/runner.rs"
cmp cache.rs "$repo/crates/server/src/cache.rs"
cmp commands.rs "$repo/crates/server/src/commands.rs"
cmp formatter.rs "$repo/crates/ghostty-vt/src/formatter.rs"
cmp terminal.rs "$repo/crates/ghostty-vt/src/terminal.rs"
cmp ghostty-error.rs "$repo/crates/ghostty-vt/src/error.rs"
cmp records.rs "$repo/crates/server/src/records.rs"
cmp session.rs "$repo/crates/server/src/session.rs"
cmp park.rs "$repo/crates/server/src/park.rs"
cmp registry.rs "$repo/crates/server/src/registry.rs"
cmp wait.rs "$repo/crates/server/src/wait.rs"
cmp vt.rs "$repo/crates/server/src/vt.rs"
cmp stream.rs "$repo/crates/server/src/stream.rs"
cmp attach.rs "$repo/crates/server/src/attach.rs"
diff -qr base64-src "${b64src%/lib.rs}"
diff -qr proto "$repo/crates/proto/src"
cmp vectors/messages.json "$repo/crates/proto/vectors/messages.json"

(cd "$repo/spec" && lean -DwarningAsError=true --run Coverage.lean "$out" --audit)

inputs > final-inputs
diff -u inputs final-inputs
{
  cat inputs sources diagnostics
  echo "Named axiom audits (claims and dependencies in each .audit):"
  wc -l *.audit
  echo "Bounds and exclusions: .agents/skills/verify-clankermux-rust/SKILL.md"
  echo "Selected translations with library models; not delivery or the separate bounded Rust oracle."
} > report
mv report passed.txt
echo "Passed: $out/passed.txt"

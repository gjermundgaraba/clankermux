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
rules=(
  Finality Limits Settings Wire Output Decoder Client
  Wait Command Shell
  Stream
  Journal Identity Status Program Removal Report Attention Clock RetainedReports
  Writer Traffic
  Errors Access
  Input Write
  Lossy WaitMark WaitArm Decision WaitDriver WaitTrace WaitAckRecord
  SnapshotTransfer SnapshotStep RestoreBudget Serve
  Log SessionState Lifecycle MarkerFile Drain OutputLog StreamSource
  WaitGrowth WaitGrowthExample
  Printable AttachmentEnd
  Size Colors Queries Palette Hex Launch Admission Shutdown
  Base64 Send SendKeys Paste Json Payload
  Read Recent HistoryRows ReadText Utf8Code Utf8Tag Last Tail Buffered Recorded TailRules
  Connection ControlJson Channel Outgoing
  Carrier Listener Origin WebSocket Verdict
  Detach Inbox ClientReply Receive Replay Screen WebMount Outbox Termination CloseOffer Arrival Settlement CliLink Greeting Pump Outer KeyScan KeyUnits KeyShape KeyPrefix KeyEvent KeyRoute
  Activity
  Pending
  PagesText PagesSession SessionJson Pages PagesBudget PageJson BudgetJoin
  SnapshotCapture
  Opening Welcome Reopening RegistryIds Registration Activation Channels Scoped
  Parking Persist SaveCut SaveFile SaveTurn SaveCapture
  ShutdownGate
  Signals ChildClock
  EventKind Publication PublicationEffects PublicationOffsets StatusEvents
  Recovery Restore Restart
  Withdrawal CloseSave
  Refresh Subscriber RefreshView RefreshTrace RefreshReplay ExitOrder Summary
  ErrorJson Discovery Writing Dispatch
  AutoAck
  CallErrors
  Param PayloadFields SessionShape
  ParamFlat
  ReadReply ReadDriver ReadFailure ReadJson ReadShape TailJson TailShape
  Instances FirstBad
)
diff -u <(find V2 -name '*.lean' | LC_ALL=C sort) <(printf 'V2/%s.lean\n' "${rules[@]}" | LC_ALL=C sort)
for rule in "${rules[@]}"; do
  lean -DwarningAsError=true -o "$out/V2/$rule.olean" "V2/$rule.lean"
done
lean -DwarningAsError=true --run Export.lean "$work"
lean -DwarningAsError=true --run PayloadExport.lean > "$work/payload.json"
lean -DwarningAsError=true --run DiscoveryExport.lean > "$work/discovery.json"
lean -DwarningAsError=true --run BrowserExport.lean > "$work/browser.json"
exports=(finality header default-limits frames access payload discovery carriers size queries browser)
for export in "${exports[@]}"; do
  if [[ ${1-} == --write ]]; then
    cp "$work/$export.json" "V2/$export.json"
  else
    diff -u "V2/$export.json" "$work/$export.json"
  fi
done
lean -DwarningAsError=true --run Coverage.lean "$out" "$work" "${exports[@]}"

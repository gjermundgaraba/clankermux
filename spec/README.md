# Protocol v2 rules

[Finality.lean](V2/Finality.lean) defines [stream finality](../PROTOCOL.md#stream-finality).
Edit `step` there, not the table. The Rust catalog and surrounding prose
still define the wire format and other behavior.

## Regenerate and check

Use the Lean release in [lean-toolchain](lean-toolchain) with its standard
library. Run from the repository root. The check uses the Lean binary from
the [Rust verification setup](../.agents/skills/verify-clankermux-rust/setup.sh)
if present, otherwise `lean` on PATH (including elan). It needs no Aeneas.

```sh
spec/check.sh --write
just protocol
spec/check.sh
just check
```

Before merging changes to the model, exporter, pin or export, run
`spec/check.sh` and review the diff. It checks the proofs, evaluates the
examples against independent expectations and compares a fresh export
byte for byte. Normal builds and CI use the [committed JSON](V2/finality.json).
`cargo xtask protocol --check` checks each rule's generated region against
that file, not against Lean. Updating both by hand can pass that check.

## What the checks cover

`exitIsFinal` and its converse characterize accepted stream sequences.
`run_append` proves that splitting or joining batches preserves the result
when the next batch starts in the previous one's returned phase. These
are laws of the specification, not proofs about Rust or browser delivery.

[Export.lean](Export.lean) evaluates every phase/frame pair. A null next
phase forbids that frame. The traces check `firstBad`, the adapter from
interleaved events to those transitions. It reports the zero-based position
in the flattened trace, including non-stream events, or null. Each successful
open replaces the previous instance on that connection and channel. Unseen
keys start in the initial phase so the adapter can check fragments. Passing
doesn't establish that an attachment exists, that a snapshot is correct or
that the server eventually sends anything.

- `examples` start with a successful open and a completed snapshot at
  cursor (0, 0). Mode `bootstrap` stops at `SNAPSHOT_READY` instead;
  `snapshot` carries the remaining bytes. Use contiguous offsets and marker
  numbers. The first bad frame can precede the client applying held frames.
- `projection` isolates instance and frame selection, including deliberately
  invalid conversations. These are not instructions for client recovery.
- `reconnect` compares a fresh snapshot of an ended session with resuming
  the same session from (0, 0). The session produced `hello` and exited with
  code 7 while disconnected. The snapshot reflects both at (5, 1); a genuine
  resume replays them. Finality alone doesn't distinguish those obligations.

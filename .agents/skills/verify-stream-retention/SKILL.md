---
name: verify-stream-retention
description: Check the Rust stream against a complete output history when changing byte retention, resize markers, ring limits, resume cursors, latest_seq, seq_at, markers_after or proto::cap. Use for bounded verification and property-based testing of Clankermux replay.
---

# Verify stream retention

A viewer can replay a gap only if every missing byte and marker is still available. If the server accepts a cursor after losing a resize, a returning Cosmos Bot viewer can render output at the wrong width.

## Run

Install [the pinned Rust toolchain](../../../rust-toolchain.toml) and run `mise install` for Zig. From the repository root, run both checks together.

```bash
ZIG=$(mise which zig) cargo test --locked -p server --lib stream::retention
```

Require both tests below to pass. They also run in `just check`. Rust can enumerate these small histories against the actual [Stream](../../../crates/server/src/stream.rs) without another runtime. The [reference model](../../../crates/server/src/stream/retention.rs) keeps every byte and marker and derives the expected suffix once the history ends.

- `all_short_histories` exhausts 16,380 cases. It runs all histories of zero through five events with byte limits 0–3 and marker limits 0–2. Histories run shortest first. Each event is a resize or an append of `[1]`, `[2,3]` or `[4,5,6,7]`.
- `arbitrary_histories` uses proptest to sample up to 64 events, arbitrary chunks of 0–64 bytes, byte limits 0–128 and marker limits 0–16. Set `PROPTEST_CASES=4096` for a longer run. These samples extend coverage beyond the exhaustive bound.

Both tests start resizes at 81×24 and add one column and one row per subsequent resize.

## Check the contract

Read [Stream, offsets and markers](../../../PROTOCOL.md#stream-offsets-and-markers). Each event is one exclusive call to `Stream::append` or `Stream::add_marker`.

- `offset` counts all bytes. `retained_start` identifies the oldest byte that fits. `read` through `read_slices` must deliver each retained suffix exactly, including the empty suffix at the end. The test also queries one position beyond each boundary when possible.
- `latest_seq` counts every marker. `markers_after` must return the retained resizes (sequence number, byte offset, columns and rows) in order for every marker cursor from zero to the latest. Markers at the first retained offset count, even when several resizes share that offset. At each queried byte offset, `seq_at` must count markers through that offset, with the last evicted sequence as its lower bound. `markers_retained_after` must reject any gap missing a marker.

For byte retention, wrapped reads, offsets, marker numbering, eviction, the marker retention decision, `latest_seq`, `seq_at`, `markers_after` and [proto::cap](../../../crates/proto/src/limits.rs), also run [the Aeneas proofs](../verify-clankermux-rust/SKILL.md). The Rust oracle generates only resize markers and stops at the latest marker cursor. The stream storage proofs check full marker records, including exits, against the entire history. They check individual queries for future marker cursors but exclude those cursors from replay. The [replay proof](../verify-clankermux-rust/SKILL.md#exit-across-batches) separately checks exit ordering across successful pulls, assuming no bytes or markers follow the source exit. These checks don’t cover counter overflow in production, concurrent clients, snapshot choice or delivery over the wire. Run [attach-resume](../verify-clankermux/features/attachments.md) for the viewer's outcome.

## Investigate and maintain

On failure, save the limits, trace, failing cursor and expected and actual values. For proptest keep the minimized input. Replay the events against the protocol by hand. Report a reproducible discrepancy in the implementation before changing the model. Update the oracle and bounds only for a documented contract change. Report a missing protocol change rather than editing the contract during verification.

In a scratch copy, try discarding markers at `offset <= start` in `append`. A resize followed by one byte with both limits set to one should retain the resize. Also try keeping the prefix of an oversized append. With one byte of space, appending `[2,3]` should keep `[3]`. Also exclude a marker at the queried offset in `seq_at` or skip the first retained successor in `markers_after`. A single resize with room for one marker must expose each mistake.

Swap `cols` and `rows` when storing a resize in `add_marker`. With room for one marker, cursor zero must return 81×24, not 24×81. Confirm each variant fails independently, restore the original source and rerun both tests.

The last production code reviewed was `114c657eb261724bafb8d87e5561a6ea4c3f2b23`. Compare the current code with that sync commit.

```bash
git diff 114c657eb261724bafb8d87e5561a6ea4c3f2b23 -- crates/server/src/stream.rs crates/server/src/stream/retention.rs crates/proto/src/limits.rs PROTOCOL.md
```

Advance the sync commit only after matching the code to the contract, exercising a broken variant for each changed invariant and rerunning the checks. Use [maintain-formal-verification-skill](../maintain-formal-verification-skill/SKILL.md) to audit changes since sync and [create-formal-verification-skill](../create-formal-verification-skill/SKILL.md) to add a proof.

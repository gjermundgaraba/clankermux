---
name: verify-clankermux-rust
description: Check Clankermux's Rust guarantees with Aeneas and Lean. Run when changing Stream byte retention, wrapped reads, offsets, marker numbering, eviction or resume decisions, or reviewing the proofs and their assumptions.
---

# Verify Clankermux Rust

Replaying the wrong bytes or missing a resize can corrupt a returning viewer’s terminal. Check retained bytes, reads across the ring wrap and markers over arbitrary finite histories of successful calls. Also run [the Rust history oracle](../verify-stream-retention/SKILL.md): it checks reads and marker queries against a complete event log on bounded inputs.

## Run from the repository root

Use Linux x86-64 with Bash, rustup, Cargo, a C toolchain, curl, GNU tar, zstd, jq, ripgrep and 10 GiB free. [Setup](setup.sh) downloads the proof tools once per checkout. It verifies the Lean and Aeneas release archives by SHA-256 and uses upstream packages and binary caches. Nothing is added to the default Rust build or CI.

```bash
.agents/skills/verify-clankermux-rust/setup.sh
```

On each change run:

```bash
.agents/skills/verify-clankermux-rust/check.sh
```

[The check](check.sh) builds proto from the lockfile, copies the current stream.rs, runs Charon and Aeneas, then checks [Proof.lean](Proof.lean). It prints the fresh working directory and source hash. Inspect Model/Types.lean and Model/Funs.lean there, not the unused external templates. Require a zero exit and all named audits with only propext, Classical.choice and Quot.sound. On failure check the tool versions and extraction.log before interpreting a proof error. To restart a failed setup, change pins or reclaim space, remove only this checkout's generated `.evidence/verify-clankermux-rust/` when idle. Set up again if the checkout moves.

## Coverage

Last verified source: `cbd61875d5529ec3ff5a08a5bfd0425df9e9ba4a`. Compare [Stream](../../../crates/server/src/stream.rs) and [the protocol](../../../PROTOCOL.md#stream-offsets-and-markers) with that revision. Check [registry creation](../../../crates/server/src/registry.rs), [session updates](../../../crates/server/src/session.rs), [attachment replay](../../../crates/server/src/attach.rs) and [tail reads](../../../crates/server/src/read.rs). Look for new writers, not only edits to the methods below. [entry.rs](entry.rs) selects the methods for translation. Its sample arguments don't constrain the theorems.

| Audited claim | What it checks |
| --- | --- |
| `historyBytes` | Concatenate all appended chunks from construction, ignoring marker additions. The ring holds exactly the final bytes that fit the original byte limit, in order. The limit stays fixed. |
| `byteCursors` | `retained_start` returns the total byte count minus the byte limit, floored at zero. `offset` returns the total count if it fits a u64 and reports overflow in the model otherwise. |
| `ringSplit` | The model exposes every split of a representable ring: the first slice has the requested length up to the ring length, and the two slices together contain the original bytes in order. |
| `readSlices` | When the total fits a u64, `read_slices` succeeds for every u64 start and end and every split of the ring. It returns `None` exactly for starts before the retained range or past the total. Otherwise the two slices together equal the complete output from start up to but excluding end, stopping at the total. For a valid cursor, starting at the total or asking for an end before the start gives an empty read. |
| `initGood`, `addGood`, `historyGood` | The constructor sets the requested marker limit and starts at sequence zero. After any finite history of successful additions and appends, the queue fits its limit. Its numbers form a consecutive suffix ending at the latest, possibly empty. |
| `addMarkers` | On a queue within its limit, each successful add_marker preserves the limit, advances the sequence by one and keeps exactly the newest entries that fit. This includes the new marker with the supplied kind and current Stream offset if the limit is positive. The full ordered marker records are compared, not just their numbers. |
| `appendMarkers` | Each successful append preserves the marker limit and latest number and removes exactly the leading markers strictly before the resulting ring start. A marker at the start stays. |
| `retained` | For every reachable state and u64 cursor, markers_retained_after succeeds and returns whether the number missed fits in the retained count. A future cursor misses zero; attach separately rejects future markers for the current incarnation. |
| `byteWitness` | A zero-byte ring counts a byte but stores nothing. With one byte of space, appending `@` then `AB` and resizing leaves `B` at start 2. Both the stream and resize offsets are 3. |
| `readWitness` | After appending `AB` to a two-byte ring, a split at 1 gives `A` then `B` for the full read. Starting at 3 is invalid. Reading from 1 to 0 succeeds with no bytes. |
| `resizeWitness` | With both limits one, new, resize and append of one byte succeed. The sole marker is exactly at the resulting ring start and cursor zero passes the marker check. |
| `capacityWitness` | At limit zero an addition succeeds and retains nothing. At limit one, two resizes at the same offset succeed and leave only sequence 2. |

The protocol promises at least the configured byte tail. The proof checks the stronger rule used by Stream and the Rust oracle. Each operation is one exclusive call. Success means the extracted model returns `ok` with checked arithmetic. This excludes failures and wrapping release executions. Extraction uses Charon 0.1.322, [Aeneas 2e3d448](https://github.com/AeneasVerif/aeneas/releases/tag/nightly-2026.11.23-2e3d448) and Lean 4.36.0. It uses Rust nightly-2026-09-17 with rustc-dev and ignores the workspace minimum Rust version only for this build.

Trust the translation and review the handwritten [deque type](Model/TypesExternal.lean) and [operations](Model/FunsExternal.lean). Lists model successful queue operations, prefix drain and slice extension, not allocation. For `as_slices` we trust that the two pieces concatenate in order. The model uses a prefix and remainder. Writers preserve a placeholder split, not the physical layout. Check that no writer has started inspecting the split. The read theorem varies it independently after every history, so it also covers layouts those writers never produce.

The extracted `index` uses Aeneas’s checked u64-to-usize conversion. Its `expect` ignores the error formatter, modeled with the unit formatter. The proof establishes that in-range reads need no error path. It does not cover the separate concatenation in `Stream::read`, absence of overflow, replay delivery or scheduling. For a real reconnect use [attach-resume](../verify-clankermux/features/attachments.md).

## Challenge the claims

Challenge the model separately. In `as_slices`, replace both uses of `q.splitAt` with `(min q.splitAt 1)`. The pieces still join correctly and the two-byte example still works, but `ringSplit` must fail: a three-byte ring can no longer split after its second byte. Restore the model.

In a disposable checkout change one thing at a time in stream.rs. Re-extract with the check above. Confirm the corresponding failure against Rust, then restore and rerun both checks.

- With one byte of space append `AB`. Keep the prefix instead of the suffix: the cursors still look right, but reading at 1 gives `A` instead of `B`. Separately, ignore the discarded byte when advancing the start, return zero from `retained_start`, or omit the start from `offset`. The expected start is 1 and offset is 2.
- Return early from append at zero capacity. One byte must still advance both cursors to 1. Also try advancing the start on a resize: with no output, both cursors must stay at zero.
- With capacity eight append `abcdefgh` then `ijklm`. Run `ZIG=$(mise which zig) cargo test --locked -p server --lib stream::` for the [wrapped frame test](../../../crates/server/src/stream.rs) and history checks. Try rejecting the earliest retained start or swapping the slices: reading 5 to 13 must give `fghijklm`. Returning an empty pair at 14 is wrong: the cursor is invalid. Omitting the second piece loses `i` from 6 to 9. Ignoring the end of [6, 8) returns `ghijklm` instead of `gh`. For a reversed end, check directly that 6 to 5 returns an empty pair, not `None`.
- Start latest_seq at 1: even the empty history has the wrong count. Advance by 2 instead of 1: two resizes with space for both leave 2 and 4, not consecutive numbers.
- Pop twice on marker overflow. With both limits one, two resizes at offset zero must leave the second marker and accept cursor 1. An empty queue would still be consecutive. Also try skipping eviction at limit zero and evicting when the count equals the limit. One resize exposes either error.
- Replace the supplied marker kind with a fixed 80×24 resize. Check a 90×24 resize directly in Rust: the history oracle checks sequence numbers and offsets, not payloads.
- Change the append eviction comparison to `<=`. With both limits one, resize then append one byte. The resize at offset zero disappears. The suffix alone can still be valid.
- Change the front marker test to `< after + 1`. One retained resize should satisfy cursor zero, but the predicate rejects it.

A tactic error isn't a counterexample. Use [the maintainer](../maintain-formal-verification-skill/SKILL.md) to distinguish proof drift from a bug and advance the sync revision only after checking the covered source. Keep the bounded oracle's revision separate. Use [the creator](../create-formal-verification-skill/SKILL.md) for a new guarantee, such as which marker sequence applies at a byte offset.

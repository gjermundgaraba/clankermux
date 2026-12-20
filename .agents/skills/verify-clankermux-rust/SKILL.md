---
name: verify-clankermux-rust
description: Check Clankermux's Rust guarantees with Aeneas and Lean. Run when changing method classes or permissions, ErrorCode, KEEPS_ATTACHMENT, Event (including variant order), ProgramState (including ACKABLE and can_ack), StatusRecord, StatusReason, Session, Attention, AckParams, Acked, CreateParams (including Default), RunParams, Started, OnExit, SizePolicy, Stream writes, byte retention, borrowed or owned reads, page context, offsets, marker numbering, eviction, resume decisions, latest_seq, seq_at, markers_after, proto::cap, default limits, serve size parsing and overrides, CLI main, Cli through Command::Serve, ServeArgs, run through serve dispatch, serve, server::default_config, protocol constants, Task::pull, cloning of Exit or Exited, frame tags, direction, channel rules, payload classification, header encoding, frame parsing, FrameDecoder, standard base64, JSON shape, discovery, ClosedReason, json_char_len, ViewportWire conversions, the binary output layout or any part of crates/server/src/records.rs, crates/ghostty-vt/src/error.rs, crates/ghostty-vt/src/terminal.rs, crates/server/src/lib.rs, crates/server/src/pty.rs, crates/server/src/ws.rs, crates/server/src/connection.rs, crates/server/src/control.rs, crates/server/src/attach.rs, crates/server/src/cache.rs, crates/server/src/log.rs, crates/server/src/registry/runner.rs, crates/server/src/commands.rs, crates/server/src/session.rs, crates/client/src/attachment.rs, crates/client/src/connection.rs, crates/ghostty-vt/src/snapshot.rs, crates/server/src/wait.rs, crates/server/src/registry.rs, crates/server/src/read.rs or crates/server/src/vt.rs (including tests), or reviewing the proofs and their assumptions.
---

# Verify Clankermux Rust

Replaying the wrong bytes or missing a resize can corrupt a returning viewer’s terminal. Check that a cursor passes both retention checks exactly when the stream can supply every missing byte and marker. Compare reads with the full history and check that writes within bounds succeed. Then check how the attachment loop orders a batch of frames. Separately check the binary layout against the protocol: two ends can agree with each other and still get byte order wrong. Also run [the Rust history oracle](../verify-stream-retention/SKILL.md): it checks reads and marker queries against a complete event log on bounded inputs.

## Run from the repository root

Use Linux x86-64 with Bash, rustup, Cargo, a C toolchain, curl, GNU tar, zstd, jq, Python 3, ripgrep and 10 GiB free. [Setup](setup.sh) downloads the proof tools once per checkout. It verifies the Lean and Aeneas release archives by SHA-256 and uses upstream packages and binary caches. Nothing is added to the default Rust build or CI.

```bash
.agents/skills/verify-clankermux-rust/setup.sh
```

On each change run:

```bash
.agents/skills/verify-clankermux-rust/check.sh
```

[The check](check.sh) prints its working directory and source hashes. It copies the selected Rust sources and builds the locked regex, tokio and proto crates, with proto’s Rust intermediate representation (MIR) available to Charon. The proto source hash enters the build key so an old modification time cannot hide a change. Charon and Aeneas translate the selected Rust. Lean checks:

- [Connection admission, handshake and request envelopes](Conn.lean).
- [Request cancellation, reuse and PTY acknowledgements](Pending.lean).
- [Connection permissions and attachment errors](Access.lean).
- [Stream retention and reads](Proof.lean), [one replay turn](Frames.lean), [batches](Batch.lean), [native cursors](Native.lean), [bootstrap dispatch](Bootstrap.lean) and [reconnect after writes](Reconnect.lean).
- [Shell marks and command history](Shell.lean).
- [Wait positions](Wait.lean), [filtering](Filter.lean), [plain text and its raw positions](Push.lean), [trimming and gaps](Trim.lean), [literal matches](Literal.lean) and [wait search](Search.lean).
- [Read and snapshot caches](#read-and-snapshot-caches).
- [Plain tail prefixes](Tail.lean), [follow cursors](Follow.lean), [launch](Launch.lean), [shutdown](Shutdown.lean), [session and command lifetime](Life.lean), [command exit files](MarkerFile.lean), [command output](OutputLog.lean), [command selection](Commands.lean), [viewport decisions](#viewport-decisions) and [event subscriptions](Subscription.lean).
- [Program status](ProgramProof.lean), [acknowledgement and restore events](AckProof.lean).
- [Session pages](Pages.lean), [label, inspect and first subscription page](PagesDispatch.lean).
- [Event publication](Publication.lean) and [terminal effects](PublicationEffects.lean).
- [Binary frames](Protocol.lean), [tag lookup](Lookup.lean), [incremental decoding](Decoder.lean) and [native snapshot boundaries](Snapshot.lean).

The check also runs a Rust probe of every possible tag, an output frame and the serialized error codes.

Inspect Model/Types.lean and Model/Funs.lean there, not the unused external templates. Check that `proto.limits.cap` has a body in Funs.lean and that `markers_after` calls it. Look for `stream.Stream.impl.latest_seq` as well as the counter field. Require a zero exit and all named audits with only propext, Classical.choice and Quot.sound. On failure check the tool versions and the translation log (for example, Model.log or History.log) before interpreting a proof error. To restart a failed setup, change pins or reclaim space, remove only this checkout's generated `.evidence/verify-clankermux-rust/` when idle. Set up again if the checkout moves.

### What passed

Use `passed.txt` in the printed directory. The check writes it only after the Rust probe, all named audits and final input comparisons succeed. Keep it with the `.audit` files for the claim names and axioms. It records the checkout revision and state, input hashes, tool versions, reviewed warnings and audit counts. A dirty or unknown revision is not a sync point. A clean pass records execution, not a review of all writers. Keep [bounded checks](../verify-stream-retention/SKILL.md) separate.

[Diagnostics](diagnostics.py) rejects changes to the expected warnings. Require empty Charon logs, including for Model. Aeneas drops these iterator fields. Check the named calls in the LLBC **before** filtering against the generated Lean and these assumptions:

- `Session::to_proto` and `Session::ack` use the default `map` on a slice iterator and `collect` on Map. Inspect [the shared iterator](Library.lean) and [slice mapping proof](Iterators.lean) against both calls.
- `FrameType::from_u8` uses the default `find` on Copied, not the slice override. `Commands::current` uses the default `rfind` on the deque iterator.
- `Connection::permits` uses the default `any` on HashMap values. [The model](Gate/FunsExternal.lean) threads the predicate through the remaining list and stops at the first match.
- `Session::attachments_finished` uses the slice override of `all`. Check that [the library model](AttachmentEndModel/FunsExternal.lean) stops at the first false load and advances past it. `printable` uses default `map` on Chars and `collect` on Map. Check the UTF-8 and control character assumptions [below](#closing-an-attachment).
- `roots` wraps a deque iterator in `peekable`. The proof models its logical suffix, not arbitrary side effects. The replay loop uses the default `filter` on the deque iterator.
- `smallest` uses the translated `filter_map` constructor on a slice and a modeled FilterMap fold. `prefix_len` uses the slice fold. `decide` and `apply_report` use slice `any`. Review callback order and state in [the model](Model/FunsExternal.lean) and Model/Funs.lean.

On a mismatch inspect the named `.charon`, `.log` and `.llbc` files before updating expectations. In a disposable copy of a passing directory, remove a warning from History.log or change the rfind call target in History.llbc while leaving the default declaration present. Run `python3 "$skill/diagnostics.py" History` with `skill` set to this skill's absolute path. Require rejection for each change and success after restoration.

## Coverage

Compare [Stream](../../../crates/server/src/stream.rs), [proto::cap](../../../crates/proto/src/limits.rs) and [the protocol](../../../PROTOCOL.md#stream-offsets-and-markers) with the last clean revision whose coverage you reviewed. Check [registry creation](../../../crates/server/src/registry.rs), [session updates](../../../crates/server/src/session.rs), [wait cursors](../../../crates/server/src/wait.rs), [attachment replay](../../../crates/server/src/attach.rs) and [tail reads](../../../crates/server/src/read.rs). Look for new writers, not only edits to the methods below. [entry.rs](entry.rs) selects the methods for translation. Its sample arguments don't constrain the theorems.

Review `Reachable` in [Proof.lean](Proof.lean). It tracks the original limits, all appended bytes and all marker additions, including evicted entries. The expected sequence is the number of earlier additions plus one. The offset is the number of bytes appended so far. Neither comes from the stored marker. Keep every successful writer in the history, without assuming what it should store.

| Audited claim | What it checks |
| --- | --- |
| `constructSuccess` | The constructor succeeds for every pair of usize limits. |
| `appendSuccess` | Appending any slice succeeds if the new total byte count fits u64 and the retained byte count plus the slice length fits usize. This covers the temporary sum before subtraction. |
| `markerSuccess` | Adding any marker succeeds if the total byte count and next sequence fit u64 and the retained marker count plus one fits usize. The push precedes eviction. |
| `historyBytes` | Concatenate all appended chunks from construction, ignoring marker additions. The ring holds exactly the final bytes that fit the original byte limit, in order. The limit stays fixed. |
| `byteCursors` | `retained_start` returns the total byte count minus the byte limit, floored at zero. `offset` returns the total count if it fits a u64 and reports overflow in the model otherwise. |
| `ringSplit` | The model exposes every split of a representable ring: the first slice has the requested length up to the ring length, and the two slices together contain the original bytes in order. |
| `readSlices` | When the total fits a u64, `read_slices` succeeds for every u64 start and end and every split of the ring. It returns `None` exactly for starts before the retained range or past the total. Otherwise the two slices together equal the complete output from start up to but excluding end, stopping at the total. The first slice ends at the ring split or sooner. Starting at the total or asking for an end before a valid start gives an empty read. |
| `ownedRead` | Under the same conditions as `readSlices`, the owned read used by wait and last-command output returns the same range from the original history in a single vector. It rejects exactly the same invalid starts. |
| `byteBefore` | For any ring split and any retained position, including the end, the page context is absent at the retained start and otherwise equals the original byte immediately before that position. Don't call it before the retained start: Rust computes the index first. |
| `copyWitness`, `pageWitness` | A wrapped copy returns `fghij` but rejects starting one byte earlier. With room for two bytes and no markers, append A, CR and LF in one write and add a resize. The preceding bytes at positions 1, 2 and 3 are absent, CR and LF respectively. |
| `initGood`, `addGood`, `historyGood` | The constructor sets the requested marker limit and starts at sequence zero. After any finite history of successful additions and appends, the queue fits its limit. Its numbers form a consecutive suffix ending at the latest, possibly empty. |
| `addMarkers` | On a queue within its limit, each successful add_marker preserves the limit, advances the sequence by one and keeps exactly the newest entries that fit. This includes the new marker with the supplied kind and current Stream offset if the limit is positive. The full ordered marker records are compared, not just their numbers. |
| `appendMarkers` | Each successful append preserves the marker limit and latest number and removes exactly the leading markers strictly before the resulting ring start. A marker at the start stays. |
| `retained` | For every reachable state and u64 cursor, markers_retained_after succeeds and returns whether the number missed fits in the retained count. A future cursor misses zero; attach separately rejects future markers for the current incarnation. |
| `historyMarkers` | The marker limit stays fixed. The queue contains the entire original marker history minus one prefix. The number lost is the larger of the count strictly before the retained byte start and the count over the marker limit. Overlapping losses count once. |
| `latestSequence` | The getter used by the [live session cursor](../../../crates/server/src/session.rs) returns the total number of marker additions, including evicted ones. |
| `replayMarkers` | For any marker cursor up to the latest, the retention check passes exactly when the cursor covers every lost marker. The iterator starts after the larger of the cursor and the number lost. On failure the result is strictly shorter than the requested suffix. |
| `replayComplete` | For any byte position and ring split, if the byte total fits a u64 and the marker cursor is not in the future, the byte bounds and marker check pass together exactly when reading to the end returns the complete byte suffix and the complete ordered marker suffix with payloads. |
| `replayWitness`, `missingByteWitness` | Append `A`, resize to 80 then 90 columns, append `B`. With both limits one, cursor (1,1) gets `B` and the second resize. Cursor (1,0) lacks a marker. With room for both markers, (0,0) lacks a byte. Both witnesses construct a history and apply the replay theorem. |
| `markerOrder` | Retained marker offsets never decrease or exceed the number of bytes written. |
| `seqPredicate` | The partition search tests whether the marker offset is at most the queried byte position and leaves its captured value unchanged. |
| `seqAt` | For every u64 byte position, `seq_at` returns the last evicted sequence (zero if none) plus the number of retained markers through that byte position, including every tie. |
| `markerCap` | For every u64 count, `proto::cap` returns the smaller of that count and usize::MAX. |
| `markersAfter` | For every u64 cursor, `markers_after` returns exactly the retained records with higher sequence numbers, in order, including their payloads. A stale cursor gets the retained suffix, a future one gets nothing. This does not decide whether replay is safe. |
| `cursorWitness` | After eviction, two resizes share byte position 2. The sequence rises from 1 to 3 at that position. Cursors 1, 2 and 3 get both resizes, only the second and neither, respectively. |
| `byteWitness` | A zero-byte ring counts a byte but stores nothing. With one byte of space, appending `@` then `AB` and resizing leaves `B` at start 2. Both the stream and resize offsets are 3. |
| `readWitness` | After appending `AB` to a two-byte ring, a split at 1 gives `A` then `B` for the full read. Starting at 3 is invalid. Reading from 1 to 0 succeeds with no bytes. |
| `resizeWitness` | With both limits one, new, resize and append of one byte succeed. The sole marker is exactly at the resulting ring start and cursor zero passes the marker check. |
| `capacityWitness` | At limit zero an addition succeeds and retains nothing. At limit one, two resizes at the same offset succeed and leave only sequence 2. |

The replay theorem combines the extracted stream methods at one state. It checks neither the caller’s branching nor whether the client really observed that cursor. It does not cover incarnation checks, snapshot choice or how the server interleaves markers and bytes on the wire.

### Connection admission

When the parser returns a frame, does the server use the right channel, body and connection phase? Check [the rules](../../../spec/V2/Connection.lean), [the Rust caller](../../../crates/server/src/connection.rs) and [the proofs](Conn.lean).

- `Rendezvous.startDefaults` takes the translated default limits into a fresh connection. `deadline` checks the selected duration and whether the timer is active. The duration model counts nanoseconds. Addition to the acceptance instant assumes a representable deadline. `readFrame` checks the selected read branch given the error kind. The biased poll order is a Lean law, not a proof of Tokio. A failed handshake stops with flush. When overflow wins the poll, the server stops without flushing.
- `parsedRoute` uses the translated complete-message parser. `decodedRoute` starts with a buffered header and arbitrary suffix. Check header failure, a short body and exactly one complete frame with its unread tail. The end position must fit usize. Both proofs carry the payload into the route and check direction, channel, control-body cap and phase. The translation roots have separate header types. `sameFrame` checks every constructor and both integers.
- `handshakeThenRequest` uses the returned connection for the next message. A successful handshake retains the decoded client and forwards the full WELCOME on channel zero. A second HELLO is excluded. `Rendezvous.Example.helloList` instantiates the join with compact HELLO and list frames, checks both parsed bodies and reaches dispatch with the same modeled request. Assume the two reads win their polls and handle observations stay fixed. A new connection has no handles. The model covers call arguments, not serialization, queue admission, delivery, the peer reading WELCOME or the server processing a typed method.
- Give the proof each payload's raw JSON and typed decode outcomes. Serde is outside the proof. A raw object exposes its last value for each key. Integer readers apply signed or unsigned 64-bit bounds. `requestHead` checks projection after duplicate collapse; `envelope` checks id recovery and admission. Assume the engine and the string slices below fit u32. `welcome` joins [the sender projection](../../../spec/V2/ControlJson.lean) for a version-2 HELLO and checks the raw version equals the typed version. The caller supplies the build and engine strings.
- `close` selects a local live handle or drops the request. It does not prove the task observes the close.

[gate.py](gate.py) extracts the synchronous decisions. Inspect the scratch gate.rs and Gate/Funs.lean. It returns writer arguments or dispatch actions in place of effects, takes decode results as inputs and preserves the HELLO assignment. Recheck the guarded call sites including [the WebSocket adapter](../../../crates/server/src/ws.rs), fatal breaks, close call and subscription flag when the digest changes. Direct extraction of `serve_with_access` and `receive` stops with an Aeneas type error at their signatures. Translating `Value::as_u64` stops in serde_json's value module. Inspect the [observations](Gate/FunsExternal.lean) instead of filling in generated templates.

In a disposable copy, change the control-body comparison from strict to inclusive, drop the forwarded INPUT payload or put WELCOME on channel one. The caller guard should fail first. After reviewing and refreshing just that guard in the copy, rerun. Expect `receive` or `outcome` to fail. Restore the originals and check the named audits again.

### Request lifetime

Check [the rules](../../../spec/V2/Pending.lean), [the Rust dispatch and completion paths](../../../crates/server/src/control.rs) and [the translated transitions](Pending.lean). A request ID alone is not a cancellation token. Registration assigns a new generation. Under the map lock, cancellation removes the entry and calls reject before the cancel reply. A completion can claim a reply only if its generation still matches. Disconnect clears the map. The statements concern calls, not writer acceptance, adjacent frames or delivery. A plain send waits for a PTY acknowledgement without registering. Its cancel can still find a different operation if the caller reuses an outstanding ID. `Ticket.sendReuse` starts with accepted wait criteria, assumes a successful enqueue and follows the returned claim through cancellation and a fresh wait under the same ID. A late successful write and its wait result cannot claim the new reply.

In gate.rs, compare [the extracted critical sections](pending.py) with register, finish and cancel. Shared mutex mutation alone loses the updated map in translation. The adapter takes the locked map by mutable reference and returns the writer arguments. The model assumes successful locks, map operations on unique signed keys and room for the next u64 serial. It gives a one-shot sender and receiver the same opaque identity. The proof checks that registration stores the sender and returns the receiver. At u64 exhaustion Aeneas reports arithmetic overflow. Do not infer release-build wraparound behavior. The proof does not cover lock scheduling, biased selection or stop notification.

The translated send chain takes the previous task from the session and assigns the next one. The new task waits for that predecessor before handling the PTY acknowledgement. Waiting for the predecessor does not wait for a separately spawned wait result. `Ticket.blocked` checks one possible order of observed calls: a later inspect and a failed cancel leave a plain send outstanding before a PTY refusal. It assumes no conflicting ticket. It does not require or prove that schedule.

For send, check that fallible waiter setup precedes enqueue and that successful enqueue precedes registration. The adapter takes the observed waiter, queue status and write acknowledgement. It passes the registration ID out of the option callback, then `Ticket.initiate` runs the translated register. `Ticket.acknowledgedAfterCancel` checks both late refusal and late success: even if completion runs, neither can answer a cancelled claim. Cancellation doesn't recall queued bytes. The previous send task is awaited before the acknowledgement branch. That caller order is guarded, not a proof that the tasks progress or that other replies wait.

To test the boundary, change the generation comparison to always accept, or reply directly instead of finishing a claimed write failure. Check the source guard first, then review the changed projection and rerun the affected claims. A successful build without `Ticket.reuse` and `Ticket.acknowledgedAfterCancel` is not evidence for those cases.


### Connection permissions

[The model](../../../spec/V2/Access.lean) distinguishes a decoded request from a typed method. [Admission.minimum and permits](Access.lean) compare Rust's method lookup and raw access check with the model for every name. Control passes even unknown names to dispatch. Restricted peers cannot do that. A session scope restricts even watch methods. `localSend` needs a live writable handle for the target on this connection. `write` checks the analogous channel lookup and its read-only and missing cases. `opening` checks the scope denial and watch override after OPEN decoding, before viewport validation. It does not establish a successful attachment.

[The adapter](gate.py) copies these Rust decisions and the native `keeps_attachment` function. It projects the request and OPEN branches to return the original forwarded value or the rejected ID or channel and code. For OPEN the forwarded value can have a forced read-only bit. Review the omitted callers, declaration context and dispatch prefix when their digest changes. Typed parsing, decoding, error messages, later state changes, queueing and delivery aren't proved. `Admission.trace` compares a list of observed admission decisions, not the order of replies.

Inspect Gate/Funs.lean for the actual `method_access`, iterator closure and error membership check. [The external models](Gate/FunsExternal.lean) assume UTF-8 strings, JSON object lookup and string observations, unique map entries in any iteration order and successful locks. The method, scope and string target used as slices must each fit a u32 byte length. [RustString.toStr_inj](Library.lean) checks UTF-8 injectivity. A larger owned ID cannot equal such a slice. Each observation supplies task completion, an atomic ending flag and whether a weak reference upgrades. These observations need not form a simultaneous snapshot or stay true until a write. No task, atomic, mutex, hash, allocator or Serde implementation is proved.

[Errors](../../../spec/V2/Errors.lean) names the codes and the three that leave an attachment open. `Admission.keep` checks the native predicate, not the caller's routing. [The catalog comparison](../../../xtask/src/access.rs) checks method class, minimum access, code names and the keep set against the [Lean export](../../../spec/V2/access.json). Run `spec/check.sh` for freshness and `cargo xtask protocol --check` for agreement. To catch a swap between two names in the same set, [the Rust probe](verify-wire.rs) also checks each displayed name against serialization. It writes the observed variant and name pairs to Gate/Names.lean. `Admission.errorName` compares each pair through the same typed projection used by `admit`, `keep` and `opening`. This finite check assumes derived Debug yields the constructor identifier and does not prove Serde.

In separate scratch copies allow scoped `describe`, remove the read-only or ending check, invert the session comparison, force watch OPEN to be writable, change the refusal code or negate the native predicate, or swap the model names of `read_only` and `input_overflow`. Require each proof to fail. Moving dispatch ahead of the check must fail the adapter guard. Restore and rerun. Pair with [the live proxy tests](../verify-clankermux/features/clients.md) for the actual peers and state changes.

### Wait positions

A match in filtered text points back into the raw byte stream. Check [wait.rs](../../../crates/server/src/wait.rs) against [Waited](../../../PROTOCOL.md#control). [The extraction](plain.py) takes the constants, Needle, Plain, both arms of `find`, the full `unscanned` and `scan` methods and the two offset assignments in `resolve` verbatim. Check the fields against the originals. In plain.rs, Search is the projection of Waiter with the output condition, scanned offset and Plain. Session keeps the live stream or a parked tag and the original `live` method. The smaller Waiter holds the same offset and Plain for the prefix of `scan` and the offset assignments. Review the omitted context, including the match consumer, when either the wait or session digest changes.

Pair each byte of nonempty plain text with an increasing raw position below `scanned`. Assume ordered runs with a start for the first byte and no starts beyond the last. Within a run starting at plain index i and raw position R, the position of byte j is R + (j − i). Adjacent runs need not have gaps. Empty text has no runs.

| Claim | Result |
| --- | --- |
| `Wait.runPredicate` | Every partition probe tests start ≤ index without changing the captured index. The slice model reuses the deque partition check for ordered answers, not a specific search order. |
| `Wait.rawOffset` | On nonempty text every byte maps to its original position. At the end, return one past the last kept byte, even with trailing controls. |
| `Wait.resolveOffsets` | For a nonempty match [i, j), report `raw(i)` and resume at `raw(j − 1) + 1`. Resuming at the next kept byte would skip intervening control bytes. A zero-width match repeats the position twice. On empty text both positions equal `scanned`. |
| `Wait.resolveLive` | Applying `seq_at` to the resume offset on any reachable live stream gives the evicted count plus all retained markers up to and including that position. |

These claims assume a valid run table. The next checks cover its construction and trimming. For text matching see [literal search](#literal-matches-across-chunks). The position proofs exclude regex matching, string conversion, the live or parked branch of `at`, retention at lookup time, timing or notification.

### Filtering output for waits

Compare [vt.rs](../../../crates/server/src/vt.rs) with [Plain::push](../../../crates/server/src/wait.rs). The proof compares the optimized Rust loop with a rule that processes one byte at a time. It keeps a byte and its raw position only when the scanner returns Text and the byte is tab, LF, 32–126 or 128–255. This is a byte rule, not Unicode validation or a claim that the result matches the rendered screen.

| Claim | Result |
| --- | --- |
| `Wait.vtFeed` | For each scanner state and byte, the actual call returns the specified classification and next state. This includes reprocessing a byte after ESC inside a control string. |
| `Wait.prefixLength`, `Wait.waitPredicate` | For any total pure predicate, the two loops return the length of the longest accepted prefix. The wait closure accepts exactly the byte set above. |
| `Wait.emptyWriter` | The derived default starts in Ground, with empty text, no runs, no next kept position and zero searched bytes. |
| `Wait.pushTurn`, `Wait.extendWriter` | Each nonempty iteration advances within the input. A kept run preserves the mapping, whether it extends an old run or starts a new one. |
| `Wait.pushText` | One push appends exactly the scalar result, including raw positions, preserves the mapping and the searched count and leaves the specified scanner state. |
| `Wait.filteredAppend`, `Wait.combinePush` | Consecutive pushes without trimming compose, including across a partial escape sequence. No claim of identical physical run tables. |

Start at the next raw offset. In addition to the run mapping, require next_kept to be absent on empty text and one past the last kept byte otherwise. The initial byte count plus input length must fit usize and the initial raw offset plus input length must fit u64. The [shared library contracts](Library.lean) assume an empty default vector and Option equality via the supplied comparator. The [wait model](Model/FunsExternal.lean) assumes successful reservation under the count bound, complete fixed-size chunks and a left fold that threads closure state. Neither covers allocation, byte capacity or layout limits.

### Trimming and gaps

A trim drops old plain text but keeps the scanner state. An input gap resets both. Compare `scan`, `find`, `drop_front` and `trim` in [wait.rs](../../../crates/server/src/wait.rs) with plain.rs and [the proofs](Trim.lean). The scan adapter starts after choosing a raw offset and chunk and ends before searching. It returns the saved plain length and the updated waiter.

| Claim | Result |
| --- | --- |
| `Wait.retainPredicate`, `Wait.dropFront`, `Wait.trimWriter` | Dropping n bytes with n below the plain length preserves the suffix and every raw position. The first run now starts at zero. Later starts shift by n. The searched count decreases by n down to zero. The scanner and next_kept do not change. |
| `Wait.limit`, `Wait.belowLimit`, `Wait.trimText` | No trim through 262,144 bytes. Above that keep the last 131,072 bytes. |
| `Wait.contiguous` | At the scanned offset, append to a valid writer and save the original plain length. |
| `Wait.afterGap` | At any different offset, start in Ground with no text or runs and save zero, regardless of the old state. |

Both scans advance the raw offset by the chunk length. Require the same bounds as push after choosing the initial state. This proves what happens given the offset, not that the caller detected every gap, ran a search or trimmed at the right time.

[The model](Model/FunsExternal.lean) checks the bounds of an unused prefix drain, applies the retain closure and writes back a mutable slice iterator. The predicate returns the same capture for every run. The pinned library rejects vector insertion at length, unlike Rust. The entry translation uses a local insertion contract allowing equality. Check with `set_option pp.fullNames true in #print entry.plain.Plain.drop_front` in a scratch Lean file importing Model.Funs: the call must use `entry.alloc.vec.Vec.insert`. Inserting at zero into an empty vector matters when trimming a single run.

### Literal matches across chunks

After a miss, how far can the next search skip? Read the [text search](../../../crates/server/src/wait.rs) and [proof](Literal.lean). In plain.rs the short scan ends before find. The full scan includes the needle check, chunk selection, find, trim on a miss and the return. Check both against the same source and inspect the `memmem` call in Model/Funs.lean. [The model](Model/FunsExternal.lean) assumes the first occurrence in the supplied slice, not a correct choice of slice or match coordinates.

| Audited claim | What it checks |
| --- | --- |
| `Wait.firstSome`, `Wait.findText` | The modeled result is a prefix at that index and nowhere earlier. The translated text arm searches from the saved byte, adjusts both endpoints and updates the next search start. |
| `Wait.firstOverlap`, `Wait.beginSearch` | Start empty. After a miss on N plain bytes with a fixed nonempty needle of length m, no new match can start before max(0, N + 1 − m). |
| `Wait.scanLiteral`, `Wait.missTrim`, `Wait.literalStep` | Each contiguous scan runs the text arm on the pushed bytes. A miss preserves the invariant through trim. A hit is the first match in the full filtered history. Resolve its raw offsets on the returned state using retained indices. |

After dropping D plain bytes, retain the corresponding suffix of both text and raw positions. D plus searched equals the full search start. Keeping 131,072 bytes covers m − 1 bytes of overlap for m up to 131,073. This is a proof bound, not a request limit. Require room for the scanned raw offset in u64 and for retained length plus chunk length plus one in usize. This contiguous case excludes regex and lost input. See below for the complete search step.

### Wait search against v2

Use [the byte and offset rules](../../../spec/V2/Wait.lean) and [their Rust proofs](Search.lean). Inspect the two full methods in Model/Funs.lean and the regex signatures in the generated external templates. `Wait.unscanned` uses the actual stream read on every reachable history and ring split, including a scanned offset beyond the end. With no output condition, neither method does work. With no live stream, the waiter still searches at its scanned offset with an empty chunk.

| Audited claim | What it checks |
| --- | --- |
| `Wait.phaseStep`, `Wait.projects`, `Wait.extend` | One byte, the whole filter and the scan prefix agree with the v2 scanner, including raw offsets. A gap resets all prior text and escape state. |
| `Wait.firstLiteral`, `Wait.searchLiteral`, `Wait.liveLiteral` | The full scan takes the selected retained suffix. It returns the earliest literal in the complete plain history since the last gap, with its raw range and retained state, or preserves the search invariant on a miss. The literal bounds above still apply. |
| `Wait.findRegex`, `Wait.regexStep`, `Wait.liveRegex` | For every supplied matcher, call it on the entire retained plain buffer, starting 65,536 filtered bytes before the old end or at zero. Transfer both indices unchanged. Keep the full buffer on success and compact it on a miss. |
| `Wait.locate`, `Wait.Example.regexWitness` | Ordered in-bounds endpoints give the v2 raw offsets. A two-byte witness composes stream creation, append, a split ring read, scan, matcher callback and offset resolution. |

Both live proofs require the prior scanned offset at or before the end, the stream length in u64 and space for retained plain length plus ring capacity in usize (one extra byte for literal). They cover the state immediately after scanning, not later locking or delivery. `V2.Wait.inReach` assumes the matcher finds a leftmost match on the supplied bytes. It does not assert regex syntax, tie breaking, equivalent context outside the retained buffer or invariance under arbitrary chunking.

[The external model](Model/FunsExternal.lean) represents a compiled regex as a pure total function of bytes and start. The adapter rejects starts beyond the buffer; the scan proof establishes that even the old end fits the new buffer. The dotted notation resolves Aeneas’s generated `regex.regex.bytes.Regex.find_at` despite the local Rust binding named `regex`. It must expand to `regexFindAt`. No regex engine is verified. In a disposable checkout, swap `m.start()` and `m.end()` in wait.rs. Expect `Wait.findRegex` to fail on a hit such as `(0, 2)`. Restore the source and rerun.

### Read scope and format

[Read.select and Read.formatOf](Rows.lean) check [the selection rules](../../../spec/V2/Read.lean) for every typed ReadParams. `V2.Read.defaults` gives plain text and the screen with no extra lines. `V2.Read.scrollbackOnly` forbids explicit scrollback, including zero, on every other scope.

[read.py](read.py) extracts [Rows::of and the format binding in read](../../../crates/server/src/read.rs). The adapter returns that binding. Check both uses of unwrap_or_default, the two generated Default implementations and the u32 to usize cast in Model/Funs.lean. Check the invalid_request code, not the diagnostic text: the string conversion model discards it. The digest guards the caller outside those selections. The proof does not select terminal contents, establish availability or cover the cache.

### Read and snapshot caches

A hit needs the same key and revision. A stale lookup removes the entry. A hit leaves the queue in insertion order: reading an old value does not keep it from eviction. An oversize insertion returns the new value without replacing anything.

The [registry](../../../crates/server/src/registry.rs) keeps two separate caches. [Reads](../../../crates/server/src/read.rs) use a ReadKey and charge the encoded JSON byte length. [Snapshots](../../../crates/server/src/session.rs) use the session ID and charge the byte vector’s capacity. The [model](../../../spec/V2/Recent.lean) describes this server policy, not a wire requirement. `V2.Recent.longest` shows that every suffix fitting both limits survives eviction after removing the old key.

[RecentProof](RecentProof.lean) checks the [cache methods](../../../crates/server/src/cache.rs):

- `RecentProof.initial` checks that the unmodified constructor returns an empty queue within both bounds. The mutex model delegates its default value to the deque.
- `RecentProof.query` checks the value and the next queue, including removal. `RecentProof.absent` and `RecentProof.lookup` distinguish the missing key from the first matching key.
- `RecentProof.publish` checks the return value and the full queue after replacement, summing charges and evicting until both limits hold.
- `RecentProof.Example.stale` threads the returned queues through creation, insertion, an oversize replacement attempt, a hit on the old revision, a mismatched revision and a final miss on the old revision.

Start each transition with the deque at successful lock acquisition, including any intervening writes. [The adapter](recent.py) replaces the receiver and lock line with that mutable deque. For insertions over 8 MiB the deque is untouched and no lock is needed. Aeneas loses the mutation behind the shared receiver for get and rejects insert. [The native comparison](verify-recent.rs) runs both versions and compares every return and queue in order.

`RecentProof.strings` verifies key equality for modeled strings. Other keys, including ReadKey, must supply that law. A revision mismatch removes a stale entry. Reusing both key and revision across session lifetimes would instead return the old value. The cache cannot enforce [session ID non-reuse](../../../PROTOCOL.md#session). Each transition assumes a queue within eight entries and 8 MiB and successful library operations within their checked bounds.

The library models deque order, not allocation or physical layout, and Arc contents, not reference counts. Recheck the three default iterator calls in Recent.llbc: position and map on the deque iterator, sum on Map. The translated sum calls the [same checked usize loop](Library.lean) as the frame encoder. The check does not prove locking, poison handling, freshness of a caller’s key or revision, or the meaning of the cached bytes.

To check the lock boundary, run the Recent extraction on an unmodified copy of cache.rs with one root, `crate::_::get` or `crate::_::insert`. The former discards the updated queue from remove. The latter fails at the eviction loop.

To challenge stale removal, replace `entries.remove(index);` with `let _ = entries.get(index);` in a scratch cache.rs. Check that the whole-file digest rejects the change. After reviewing and updating only the scratch digest, generate recent.rs and restore the original cache.rs for the native comparison. It should fail on the mismatched revision. Separately translate the changed recent.rs and run the unchanged proof. `RecentProof.lookup` should fail because the returned queue still contains the stale entry.

### Plain tail prefixes

The [tail and record reader](../../../crates/server/src/read.rs) can copy a block of printable ASCII at one JSON byte per character. A quote or backslash would cost two, so the fast path must stop before it. [The proof](Tail.lean) reuses the scanner's two prefix loops with this reader's own predicate.

| Claim | Result |
| --- | --- |
| `Tail.fresh` | Start with empty text, no pending bytes, zero charge, Ground and the supplied previous byte and cut flag. |
| `Tail.plainPredicate`, `Tail.plain` | Take exactly the longest prefix of bytes 32–126 excluding 34 and 92. Append the corresponding ASCII, charge one per byte and remember the last byte, keeping the old one for an empty prefix. Do not change the scanner, pending bytes or cut flag. |
| `Tail.window` | For consumed < max and json ≤ budget, apply that rule to at most the smaller of the remaining allowances. Both consumed plus the returned count and the new JSON charge fit their budgets. |

For a direct plain call require the starting charge plus the accepted length to fit usize. [Shared library contracts](Library.lean) check both range comparisons and propagate Option failure. [The string model](Model/FunsExternal.lean) accepts only ASCII in the conversion and string append, and the proof rules out those model failures. Assume representable UTF-8 string length after appending and successful allocation. The charge alone cannot guarantee either.

Compare the selected fields, constructor, plain method and two statements in [read.py](read.py) against server-read.rs and the generated read.rs. The plain_window adapter returns the count before the caller advances. The digest guards the rest of the reader. This does not prove when the fast path runs, how the slow path handles UTF-8 and controls, rollback, page reassembly or the serialized reply size. Keep the [JSON oracle](../../../crates/proto/src/tests.rs) and real reader tests.

### Starting a terminal or command

A plain run has a result watch but no screen. An interactive run gets a screen but does not park it. Compare [the launch rules](../../../spec/V2/Launch.lean) with [the Rust refinements](Launch.lean), the generated launch.rs, [registry.rs](../../../crates/server/src/registry.rs) and [runner.rs](../../../crates/server/src/registry/runner.rs).

| Claim | Check |
| --- | --- |
| `LaunchCheck.defaults`, `prepared`, `check` | Check the shell and home fallbacks, cwd and argument byte limits, a nonempty argument list and NUL rejection. Validate environment values before dropping overrides of inherited keys. The limits apply to UTF-8 bytes. Require the argument sum, individual strings and paths to fit usize. |
| `create`, `run`, `launchCreate`, `launchRun` | Check the arguments passed to preparation, including omitted vs empty argv. A run requires a log directory even before the stopping check. On admission check routing to a pipe or the terminal path. Check PTY environment overrides and screen options. `attributes` pins each on-exit and size policy constructor. |
| `started`, `response`, `createResult` | Check the admission, [log](#command-exit-files), engine and spawn outcomes together. For create, a log failure precedes a bad size or label. For run, check which directory the caller selected and match the reply ID and path. |
| `registration`, `parking` | On success check retained files, the [entry and lookup](#session-and-command-lifetime) under the reply ID and the [creation event](PublicationSources.lean). Match the watch and stop token for a command. On failure, the Lean composition leaves the entry map and event queue unchanged. Check the guarded Rust between slices for earlier effects. Check the managed bit and parking gate separately. |
| `plainStdio`, `terminalStdio`, `winsize`, `spawnFailure` | In [pty.rs](../../../crates/server/src/pty.rs) inspect the input and both outputs, row and column order and the error mapping. Assume successful descriptor copies. These are requests, not syscall guarantees. |

[The adapter](launch.py) keeps the error mapping and early returns. Supply the observed engine and spawn outcomes, not the reply codes. [External operations](Launch/FunsExternal.lean) take passwd, variable and path observations after any lossy conversion. Use unique environment keys. Compare lookups, not tree shape. A directory supplies the temporary path and file identity on success. Assume tempfile honors the cleanup flag.

Lean sequences the translated slices. `V2.Launch.successfulStart` preserves the admitted command and selected screen, not all fields of an initialized snapshot. For successful registration use an ID that fits the registration bound and a snapshot of the supplied screen with that ID. Check the source between slices before accepting a new context digest, especially the launch token lifetime, handoff of the newly spawned child and order of registration and notification. Neither registration nor file retention proves ID freshness, descriptor ownership, actual cleanup, scheduling or delivery.

In a disposable copy, swap the winsize axes. Check the PTY size for a nonsquare request. With the original sources for earlier guards, substitute server-pty.rs immediately before generating launch.rs. Check the corresponding proof fails, not just source comparison. Restore and rerun.

### Shutdown

Closing admission and finishing commands are separate barriers. Compare [the order and blocking rules](../../../spec/V2/Shutdown.lean), [stop](../../../crates/server/src/registry.rs), [wait_for_commands](../../../crates/server/src/registry/runner.rs) and [ShutdownCheck](Shutdown.lean).

- `schedule`: close admission, cancel commands and wait for launches without a timer. Request one timeout for all command watches. Check final save requests, attachment and connection drains and unlock order. Timeouts are in nanoseconds.
- `refused`, `refusedRun`, `runWithoutLog`, `cancelled`: check the stopping gate and selection of `stop_commands` as the parent token. Assume Tokio propagates cancellation to the child. Without a log directory, run returns `invalid_request` before that gate, not the unconditional `internal` in [the protocol](../../../PROTOCOL.md#persisted-state).
- `registeredWatch`, `registeredExample`: after launch drain returns, supply a snapshot containing the registered entry. If earlier watches have settled and this one is pending, the model waits before seven seconds and skips the pending suffix at expiry. Measure elapsed time from one shared timer origin. A closed watch need not have a result. A join error continues the loop. It does not establish a successful save.
- `save` and `closing`: inspect final save or removal requests and the closing actions for each terminal. Neither a final save nor a released lock guarantees a command result.

[The adapter](shutdown.py) records calls without running futures. The [bridge](Shutdown.lean) composes the translated order, timeout, selectors, wait predicate and join condition. The loops, distinct park and close snapshots and blocking prefix are Lean models. Snapshot membership and order, the link between the child token and the registered token, watch observations, join outcomes and elapsed time are supplied. Check the original await points, locks and timeout scope before changing a digest. Task progress and signal delivery are not proved.

In disposable copies, change STOP_AFTER from five seconds to four. A blocked result watch must now time out one second earlier. With the changed runner.rs just before generating shutdown.rs, check `ShutdownCheck.schedule` fails. Restore and rerun.

### Session and command lifetime

Losing a screen need not lose a result. [The rules](../../../spec/V2/Lifecycle.lean) track a terminal separately from a managed command, its cancellation token and its result watch. Compare [Session](../../../crates/server/src/session.rs), [Registry](../../../crates/server/src/registry.rs), [command entries](../../../crates/server/src/registry/runner.rs) and the generated lifecycle.rs with [Life.lean](Life.lean).

| Audited claim | What to check |
| --- | --- |
| `Life.classify`, `guards` | Running needs a live body without an exit time, not a PID or an open PTY. A parked body without an exit time is restored. An exited remove-on-exit terminal counts as gone even before removal. |
| `Life.endCall`, `releaseHeld`, `close`, `ended` | Ending a live terminal advances the revision, saves the timestamp and exit, clears the PTY and flushes notices followed by held notices at their original offsets. It adds an EXITED with the same exit at the current byte offset. For a running source, the resulting history satisfies the exit rule. |
| `Life.dispatch`, `removeNow` | Request pending events before the exit event. While stopping, request nothing more here. Otherwise request erasure and deferred removal or a park. Immediate removal retires the entry first. Only a returned screen triggers marking, closing attachments, waking, erasing and emitting removal. |
| `Life.registerScreen`, `registerCommand`, `visible`, `get`, `cancel`, `withdraw` | Insert the requested handle and entry at the supplied ID. Lookup needs a screen. Stop needs a command. With no observed result, set its cancellation flag. Otherwise leave the flag unchanged. Retirement keeps the command only if the result is unsaved. No other map entry changes. |
| `Life.receiver`, `observe`, `query`, `afterRemoval` | Select the command watch. Only a positive timeout requests a wait. Check the duration in nanoseconds and the predicate on any watch value. Use the supplied observation after any wait with [follow](#follow-cursors). After immediate removal, lookup fails but follow still selects the unsaved watch if present. |

Inspect [the adapter](lifecycle.py) and [external operations](Life/FunsExternal.lean). The pinned translator loses writes through a mutex guard. The adapter passes the already locked map by reference. For the terminal lookup it copies the returned handle inside the closure instead of borrowing through `and_then`. For retirement it expands the first mutable lookup's `?` to an early return. The unadapted forms fail on a borrowed callback and an ill-typed backward function for `branch`. [The map](Life/TypesExternal.lean) uses pointwise lookup, not tree order. Assume exclusive access, stable handle identities, successful copies, string slices whose byte length fits u32 and one watch observation per borrow. The map model does not track changes through aliases of a cancellation token. The cancellation flag does not count requests or establish process delivery. Compare error codes, not diagnostic text. The adapter omits the formatted lookup message. `Life.retain` checks the cleanup flag before file conversion, not persistence.

For follow, the translator reports an internal error at the lookup when the match and wait stay in one body. The adapter lifts the lookup to a function called at that point. It returns the receiver, duration and result of applying the wait predicate instead of awaiting Tokio. This describes the decision if the caller reaches the lookup. The number of polls, timeout expiry, closure and final watch value are external.

For exit, require the [stream history bounds](#coverage), room for the combined notices in usize and one revision increment in u64. Check Life/Funs.lean for the actual clone and method order. The adapter takes a timestamp, treats notices as opaque handles and calls the translated stream marker operation. It records the input to the flush, the reason for dropping transient records, summary fields and notification requests. It does not execute handlers or prove event contents. The registry adapter observes calls, not their completion. The status drop model records the call, not whether it changed any records. The announced model records the supplied summary, not which fields change. Recheck the omitted scopes, arguments, lock boundaries and asynchronous calls before changing a digest. The proofs do not establish launch success, scheduling, disk retention, subscriber delivery or task ordering.

In disposable copies, invert the unsaved test in `retire`, replace `from_millis` with `from_secs` in `follow` or leave the PTY set in `Session::end`. The other adapters reject these source changes before the lifetime proofs run. To isolate this check, start with the original inputs and copy the changed runner.rs or session.rs into the check directory just before `mkdir Life`. Require `Life.withdraw`, `Life.observe` or `Life.endCall` to fail after extraction, not just the final source comparison. For a live check, run [`commands_report_exit_despite_an_open_descriptor_and_failed_publication`](../../../crates/clankermux/tests/cli.rs). It creates a directory in place of the exit marker and follows again after removal. Expect the same exit with `unsaved` and no listing. Restore the source and rerun.

### Follow cursors

Skipping older output to meet a byte limit is not log damage. Compare the [parameter check](../../../crates/server/src/registry/runner.rs), [log reader](../../../crates/server/src/log.rs) and [proof](Follow.lean). With a completion, the end is its recorded offset. Otherwise use the observed length. In order:

| Claim | Result |
| --- | --- |
| `Follow.parameters` | Allow 1–65536 bytes, default 65536, with timeout absent or at most 300000 ms. Reject other values with InvalidRequest. |
| `Follow.exitCopies`, `Follow.Example.signal` | Copy any supplied exit code or signal. Even when the log cannot open, a known TERM signal survives. |
| `Follow.missing`, `Follow.metadata` | An open failure gives an incomplete result. Failure fetching length after open gives Internal. |
| `Follow.past`, `Follow.mismatch` | After fetching metadata, reject after beyond the end with InvalidRequest before comparing recorded and observed lengths. A mismatch then gives an incomplete result. |
| `Follow.delivery`, `Follow.payloadBytes` | With valid limits, a successful read gives the last min(end − after, limit) raw bytes through end. Only the recorded incomplete bit can mark that result incomplete. A failed read gives an incomplete result without advancing. |
| [`Follow.sharedExit`](LogRefinement.lean) | Both generated `Exit` copies preserve the same code or signal under the [stream projection](StreamProof.lean). |
| [`Follow.checked`](LogRefinement.lean) | Refine [`V2.Log.follow`](../../../spec/V2/Log.lean) for any decoded parameters, directory, marker, watch observation and file. A known result survives a closed watch. A closed watch with no result gives Internal, not a fallback to disk. |
| [`Record.selection`](Record.lean) | Refine `V2.Log.record` through [record](../../../crates/server/src/read.rs)'s call to the text filter and check of the consumed count. An incomplete marker, length mismatch or failed read gives Internal. A missing directory or marker gives NoSuchSession. |
| `V2.Log.readBoth` | For complete, readable logs and valid parameters, follow and record select the same newest raw bytes, offsets and exit. |
| `V2.Log.previousByte`, `V2.Log.fullWindow`, `Record.selection` | Record reads one preceding byte when possible, even at the end of a nonempty log. On success, it passed that context to the filter with partial-line skipping off. Only consumption of the whole window permits success. |

Every progress response preserves exit and unsaved if known. On open failure, in-range length mismatch or read error, data is empty and both offsets equal after. A recorded incomplete flag does not prevent delivery. At the end a zero-length read succeeds. A length check cannot detect same-length corruption.

[The adapter](log.py) keeps the parameter guards, directory checks, follow after the wait, progress, completed and record. It supplies the selected watch and its observations after any wait. The [marker checks](#command-exit-files) supply the disk answer. Successful blocking dispatch, file path, [registry error conversion](../../../crates/server/src/registry.rs) and field projections are assumptions. The session ID's UTF-8 byte length must fit u32 for the translator's string slice. Review the omitted context hashes here and in [read.py](read.py) when the callers change.

[File observations](Log/TypesExternal.lean) separate open, metadata, available output and read errors. The [model](Log/FunsExternal.lean) treats read_exact_at as one final outcome, not a single syscall. It allows growth, short data or a damaged buffer. It models encoding as one recoverable character per byte, not Base64. Inspect Log/Funs.lean: only the successful buffer should go to encode and its result straight to data. The model distinguishes formatted text and literal conversions from empty data with a nonempty placeholder and one character per literal byte.

For record, inspect `read.Filter.run` in that model. The text field carries the actual filter inputs: context, bytes, flags and budget (frame limit capped to usize minus 4096, saturating at zero). The consumed count is arbitrary. Unless it equals the entire requested window, record must return Internal. The proof does not establish what text the filter produces or how much it consumes.

Run `ZIG=$(mise which zig) cargo test --locked -p clankermux --test cli` for real log reads. The [lifetime checks](#session-and-command-lifetime) cover watch lookup. Asynchronous waits, error messages, serialization, operating system behavior and durability are outside these proofs.

### Command and terminal output

A failed log write must not discard the bytes that reach an interactive terminal. Compare [read_output](../../../crates/server/src/registry.rs), [Output::wait](../../../crates/server/src/registry/runner.rs) and the two completion paths against [the drain](../../../spec/V2/Drain.lean) and [publication rules](../../../spec/V2/OutputLog.lean).

| Audited claim | What to check |
| --- | --- |
| [`OutputLog.readOutput`](Drain.lean) | Follow any finite observation list on which the reader stops, with total bytes fitting u64. Check each prefix, output handle, emission request, write, flush and yield. The 65,536-byte buffer and 262,144-byte yield threshold when not logging are implementation choices. A failed write stops logging, not reading. Interrupted or stale readiness retries. Linux EIO means clean EOF only for a PTY. |
| [`OutputLog.wait`, `managed`, `created`](OutputLog.lean) | Match the completion offset, exit and incomplete bit to that drain and the supplied child outcome. Check the session handle for PID clearing, the writer shutdown requests, and the final exit or retirement. For a managed command attempt publication even on an incomplete log, send the result before exit or retirement and mark it unsaved on any publication error. For a standalone terminal skip publication on an incomplete log or without a directory. |
| [`OutputLog.retirement`](OutputLog.lean) | Given a registry that observed the value sent for that ID, join [immediate removal and follow](#command-exit-files). A watch remains precisely on publication failure. Use a separate disk observation after removal. The proof does not assume that publishing succeeded, the file survived or the command retained a screen. |

[The adapter](output.py) runs the wait, notification and PID update before reading. This is not an ordering guarantee for the concurrent Rust tasks. Inspect the omitted task setup, notification, biased select and lock scopes before updating a digest.

A poll supplies the readiness and read results, write outcome and timer observation. Missing elapsed time represents a poll before the timer starts. The [external operations](Drain/FunsExternal.lean) assume an ideal timer: a managed command expires when the supplied elapsed time reaches the requested duration. Assume expiry wins a readiness tie. This checks the threshold from polling the notified timer, not Tokio’s clock granularity or a deadline from process exit. Neither a pending write nor a flush races this timer. To check the difference, hold a pipe writer open past 500 ms, delay the first timer poll and close the writer before that delayed timer expires. EOF can still win.

Treat callbacks, cancellation, process outcomes and Linux I/O as observations. A write attempt records its full input, not a promise of file contents. Check calls to the [marker publisher](#command-exit-files), not actual serialization. A watch update is an assumption at the receiver. Scheduler progress, absolute deadlines, external task completion, later restart and the effects of terminal handlers are outside these claims.

In a disposable registry.rs change `s.output(&buf[..n])` to `s.output(&buf[..0])`, then separately truncate the argument to `file.write_all` the same way. For an interactive command writing three bytes and exiting, check the terminal stream and the log separately. Both mutations must fail [the reader proof](Drain.lean) after fresh extraction. To bypass earlier caller guards, substitute registry.rs in the scratch inputs just before the Drain extraction. Restore and rerun.

### Command exit files

A known result after terminal removal need not come from disk. [The rules](../../../spec/V2/MarkerFile.lean) separate the stored fields, publication outcome and bounded read. Compare [log.rs](../../../crates/server/src/log.rs), the generated marker.rs and [MarkerFile.lean](MarkerFile.lean).

| Claim | Required observation |
| --- | --- |
| `MarkerFile.create`, `publish` | Create a log with the ID, a `.log` suffix and no random bytes. Publish the exit through a temporary file. Check each failure and pass the written fields to the no-clobber operation only after a successful write. |
| `MarkerFile.opening`, `completion` | Check the UUID parser result and 36-byte ID length. Request a read with Linux `O_NOFOLLOW` and `O_NONBLOCK`, require a regular file and bound the reader to 1024 bytes. An invalid ID or missing file gives NoSuchSession. Other open, read or decode failures give Internal. |
| `MarkerFile.diskResponses`, `afterRemoval` | Feed the lookup result to [record](Record.lean) and [follow](LogRefinement.lean). Immediately after removal, a saved command has no watch. An unsaved one keeps its watch and uses the known result instead of the disk answer. Assume the watch closes with that same result. The disk answer is a possible observation, not an assertion that a lookup runs in both cases. |

Check in log.rs and Marker/Funs.lean that invalid IDs return before the open call. The proof checks the result, not whether an unused open occurred.

[The adapter](marker.py) represents the fixed `.exit` filename by its ID. To expose writes, pass an exclusive file handle to the serializer and return a receipt with the ID and stored fields on publication. The [external operations](Marker/FunsExternal.lean) supply UUID validity, directory, file and parse observations, not a proof of Serde, UUID syntax or the operating system. Store exit, offset and incomplete, never unsaved. Compare error codes, not messages. The open flags and the 1024-byte reader are implementation choices, not wire requirements. Use the same ID and frame bounds as for [follow](#follow-cursors).

In a disposable copy, change `take(1024)` to `take(1023)`. With 1003 spaces and `{"code":7,"offset":4}` the file is exactly 1024 bytes. Expect a parse failure with the shorter prefix. To isolate `MarkerFile.completion` from earlier source guards, replace log.rs in the scratch directory immediately before the Marker extraction. Restore and rerun. Also try a 1025th byte after a valid prefix: the current reader never sees it.

### Command selection

When a new prompt arrives, [last_command_bytes](../../../crates/server/src/read.rs) still needs a record with an output offset. Check the [observers](../../../crates/server/src/commands.rs) against [the proof](Commands.lean), including on restored histories with arbitrary fields and order.

| Claim | Result |
| --- | --- |
| `History.current`, `History.currentOutput`, `History.currentNone` | Select the last record with an output offset. Return None exactly when no such record exists. |
| `History.allCommands`, `History.loadCommands` | Export every record in order and load the supplied records in order. Export requires the length to fit usize. |
| `History.allAfterLoad`, `History.restoredCurrent` | Loading then exporting preserves the vector. Exporting then loading preserves current. Neither depends on physical queue layout. |
| `History.currentV2`, `History.persistV2` | The [v2 selection rule](../../../spec/V2/Command.lean) skips a later prompt with no output. Export and load preserve all four fields, including the signed exit code, in order. |

[The adapter](history.py) copies the type and three methods into history.rs. The digest covers the entire file. Recheck every writer and import before updating it. Use optimized MIR with the inline options in check.sh for this translation. The default translation cannot handle the copied iterator. Inspect History/Funs.lean for the actual Copied.next, collect via from_iter, the output predicate and the reverse search. The warning in History.log about rfind missing from the double-ended iterator trait is expected. Check History.llbc before trait filtering: the deque implementation must resolve rfind to TraitDefault. [The model](History/FunsExternal.lean) calls next_back and the predicate, threads state and assumes ordered vector conversion and iteration. History uses the Saved namespace so the optimized extraction can share [deque operations](Model/FunsExternal.lean) with Stream without shadowing the default extraction’s protocol types.

[The command model](../../../spec/V2/Shell.lean) starts with semantic marks. A waiting prompt absorbs redraws and the next output start. A primary replaces a range ended without output. Output with no waiting prompt starts a new range. Only the last record can take an end and optional signed exit, and only if it has not ended. Check the [writer proof](Shell.lean) and both generated translations.

| Claim | Result |
| --- | --- |
| `Shell.projection`, `Shell.initial`, `Shell.current`, `Shell.push`, `Shell.applyMark` | Empty default. Actual selector via field-wise conversion. Push keeps the newest suffix, even at zero capacity. Each decoded mark gives the specified flag and all records. Allow arbitrary loaded fields; leave room in usize for one extra record. |
| `Shell.same`, `Shell.changed`, `Shell.mark`, `Shell.retain`, `Shell.primary` | Mark reports a change exactly when current differs. A primary, even a redraw, filters old offsets below the retained start, then keeps the last 1,024 including this one. Assume at most 1,024 initially. |
| `Shell.callbacks`, `Shell.delivery` | Supply a sequence of decoded marks with offsets and optional exit codes. The semantic callback skips input and end. On end the companion callback appends one notice. Check the returned notice queue after every sequence. |
| `Shell.flushTurn`, `Shell.batchAfterLoad` | Compose the command arms on any finite list of notices. Check prompt offsets, commands, accumulated change bit and exact new start/end events with session ID, even a duplicate end. Use one fixed retained start. |
| `Shell.callbackHistory`, `Shell.Example.history` | Feed the actual notice queue to those arms. Compare with the model on all supplied marks, including input. Run [export and reload](Commands.lean) on the resulting commands. Compare the restored records and current command. Allow room for existing events, pending notices and one more event per input. |
| `Shell.persistedAfterLoad` | Export and reload preserve all records and selection even for a live queue that starts above its cap. Both the starting length and the cap must be below usize::MAX. `applyCeiling` and `Observed.flushCeiling` bound the count by the larger of those two, not necessarily the new cap. For a standalone Commands value, finishing the last record does not trim the queue. Pushing a new record enforces the cap. |

`Shell.Example.reducedLimit` gives a counterexample to the [per-session command limit](../../../PROTOCOL.md#commands) across a restart. Export two commands at a limit of two. The translated load takes no limit argument and restores both, violating `V2.Command.Within` at one. Check this with the server library: park two commands and reopen the same state directory with `limits.commands = 1`. [Registry::restore](../../../crates/server/src/registry.rs) loads the queue into a parked session. [Session::flush_effects](../../../crates/server/src/session.rs) returns immediately, so no later prompt trims that session. The [CLI](../../../crates/clankermux/src/main.rs) has no command-limit override. The proof checks the in-memory round trip, not a server restart.

Inspect [history.py](history.py) and shell.rs. Direct extraction fails in Aeneas on the first filter in commands.rs:36: `Unreachable` translating FnOnce on `&&mut Command` (InterpBorrows.ml:1542 with `-print-error-emitters`). Reproduce by replacing `|c| waiting(c)` in shell.rs with the original closure and rerunning the Shell extraction. The adapter lifts exactly that predicate into a function of `&Command`. Trust that reborrowing the same record once for those two field reads preserves this read-only expression. [The differential probe](verify-commands.rs) compares the original and lifted writers on 1,428 cases. It cannot establish equivalence. The kernel proof checks the lifted writer, including both predicates and the loop.

Use default MIR for Shell: optimized MIR inlines deque length into inaccessible storage. [Shell's library model](Shell/FunsExternal.lean) calls the optimized History selector in the Saved namespace. Check the field conversion both ways and that both projections start from the same Rust current. Model `back_mut` by replacing only the final element on writeback. The ordinary Option filter template lacks writeback. For these mutable filters, call the translated predicate; keep the original on rejection, pass back the updated reference on acceptance. Check that both accepted branches return a present record. Shell reuses [Model's deque operations](Model/FunsExternal.lean) and [Recent's retain](Recent/FunsExternal.lean), which threads the predicate state. String clone preserves the ID. Assume representable sizes and successful allocation.

The [session](../../../crates/server/src/session.rs) projection includes only command notices and the affected fields. Inspect the two callback bodies, the [trampoline](../../../crates/ghostty-vt/src/terminal.rs), prompt_started before status cleanup, mark and both event arms. A prompt continue returns the dirty flag to the next modeled turn. This checks the arms and their composition, not the loop, notice delivery, status cleanup, park I/O, decoding by Ghostty or other session effects. The command-only coalescing law assumes an initially current announcement. It does not prove the check of title, pwd and attention or the emission of session_changed. The prompt FIFO is an implementation observation: 1,025 primaries at multiples of eight can hide offset 8 even with all bytes retained. A newly appended 8 can also predate retained start 10. Run `ZIG=$(mise which zig) cargo test --locked -p server --test read --test park --test events --test wait` for caller paths.

In disposable copies first check that [history.py](history.py) rejects edits to commands.rs and [session.py](session.py) rejects the following session.rs changes. Review and refresh only the affected digests there, then re-extract. After a primary at 8, output at 32 and end at 42 with exit −1, then two more output starts at 59 and 67, capacity two must keep [59,67]. Pop the back on overflow to leave [8,59]. Write start instead of offset on output to get 8 instead of 32, or store exit zero. Invert the empty-line predicate and send prompt 8, end 16, prompt 24 to see two records rather than just the waiting one at 24. Separately change retention to strict greater-than: with start 8 and primaries 8 and 16, only 16 remains. Raise PROMPTS by one and try 1,025 primaries without byte loss. Change the dirty comparison to equality: even the first prompt now reports a change. Start at 24, end at 34 and send a duplicate end at 42. Lose the exit at the callback, stamp the start event with zero, or replace the dirty OR by assignment on end (losing the change at 42). For the differential, break only the lifted predicate: command history after a redraw must still match the original.

### Input queue and PTY writes

Compare [session.rs](../../../crates/server/src/session.rs), [registry.rs](../../../crates/server/src/registry.rs) and [the extractor](input.py) with input.rs and write_turn.rs. The existing session and event digests cover the queue and writer surroundings. Review them before changing a digest.

- [InputProof.queue](InputProof.lean) follows the running check through the offer and back to the session. The pinned translator cannot pass a function item to `ok_or_else`. Compare both branches of the only rewrite in `push_input`: the closure captures nothing, calls the same `closed_pty()` on absence and forwards the same arguments on presence. The offset and touch observers stand for the stream end and a call to `touch`, not the clock or a wake. A successful empty unit touches but preserves the last input offset. An inactive session or missing PTY returns not_running. A closed semaphore returns input_overflow. [The result check](InputProof.lean) compares the code and the exact text via [bytesRoundtrip](Conn.lean). An active session with a missing PTY is distinct from a parked or exited session.
- [Queue adapters](Queue/FunsExternal.lean) use a supplied permit count (or a closed semaphore), the requested count as a permit and a sender response for the whole unit. Check [the aliases](Queue/TypesExternal.lean) and the pinned Tokio `try_acquire_many_owned` and `UnboundedSender::send`. The observer must agree for every byte vector, physical completion identity and permit count. Check [unitFields and distinctCallbacks](InputProof.lean) even when the bytes are identical. Compare the permit on the offered unit, not its byte count. [stateFields](InputProof.lean) distinguishes no prior input from offset zero, preserves the touch flag and checks the original PTY and budget. [The budget bound](../../../spec/V2/Input.lean) assumes free capacity accounts for all outstanding units. Neither the sender response nor the proof records channel state, implicit drops or permit lifetimes.
- Check [overlapping failures](../../../spec/V2/Input.lean) after [PTY EOF](../../../crates/server/src/registry/runner.rs). With a running child and a retained queue whose receiver is gone, a one-byte budget gives `not_running` for one byte and `input_overflow` for two. [receiverGone](InputProof.lean) assumes every send would fail. It does not infer when the receiver drops. A send already blocked in the writer has passed admission.
- [WriteProof.write](WriteProof.lean) checks one unit. [The writer observer](pty_writer.rs) replaces the wait and erases the conversion of a write error. Supply the readiness and I/O outcomes, including would-block. Compare the pinned Tokio `AsyncFdReadyGuard::try_io`: even on would-block it calls the closure. [The adapters](WriteTurn/FunsExternal.lean) pop the next outcome and return the closure's updated write log. A [valid finite run](../../../spec/V2/Write.lean) needs room for the trace and cannot write more bytes than remain. [receiptFields and callbackFields](WriteProof.lean) compare the original bytes, readiness tags and write counts, and the supplied physical completion key, count and receiver availability. The caller must link the received key to the sender at enqueue, even when requests reuse a logical ID. The proof records each attempted suffix and counts explicit releases separately from calls on the completion sender. Check their order in Rust. It does not check OS effects or delivery.
- `WriteProof.ordered` composes the turns in a supplied receive order. It does not translate the outer async loop or prove FIFO. In `WriteProof.Example.retry`, short write, would-block and retry attempt `ab`, `b`, `b`. The completion attempt with key 13 fails on a closed receiver and does not prevent the next unit. That unit attempts `cd`, then fails on `d` with no completion attempt.

In disposable generated Rust, clear `done` at the offer or restart each write at byte zero. Re-extract and require the respective proof to fail. Run `ZIG=$(mise which zig) cargo test --locked -p server --test attach --test wait --test control` for input overflow, send waits and PTY closure.

### Viewport decisions

Given the attached viewers at decision time, which column count, row count and owner does the server select? Compare [session.rs](../../../crates/server/src/session.rs) with [session.py](session.py), the generated size.rs and [the proof](Viewport.lean). Review the viewer list, current size and surrounding effects before changing the digest.

Trace the inputs separately: [OPEN and close](../../../crates/server/src/attach.rs), [viewport](../../../crates/server/src/connection.rs) through report_coalesced, and [resize](../../../crates/server/src/control.rs) through set_policy and apply_report. Both set_policy and remove_attachment also call smallest directly.

| Claim | Result |
| --- | --- |
| `Viewport.smallest` | None exactly when there are no reported viewports. Otherwise both dimensions are lower bounds on all reports and each comes from a report. They need not come from the same viewer. |
| `Viewport.chooseSize` | Explicit resize uses the supplied size and clears the owner under every policy. For a viewer report, Latest uses the supplied size and sets the owner to that ID if still attached, otherwise clears it. Smallest uses the minima or falls back to the current size. Fixed uses the current size. Both preserve the prior owner. All decisions preserve the policy and viewer list. |

[Size.lean](../../../spec/V2/Size.lean) defines the [protocol rule](../../../PROTOCOL.md#size). Use the [policy proofs](Size.lean) and [resize proofs](Resize.lean) together. All selection results describe **requested** dimensions. A request is not a marker.

| Claim | What to check |
| --- | --- |
| `Sizing.checkSize`, `checkResize`, `explicitSize` | Nonzero u16 axes. Control needs at least one axis or policy. Missing axes come from the supplied current size. Check the error code, not the erased message. |
| `Sizing.submitted`, `delayed` | Given the unique viewer lookup result, recording and queuing match `Window.submit`. The latest sender and dimensions win. Omitted cell axes and profile inherit independently. Recorded changes stick. Only an idle timer reaches the scheduling site. A wake takes the report and resets the timer. For a running session, apply that sender’s report even if the sender left. An immediate application clears the report without canceling the timer. |
| `Sizing.selection`, `setPolicy`, `close` | The viewer list and owner follow the model. Reapplying a policy clears the owner. Smallest recomputes immediately, and on close only while running. Neither operation clears a pending report. |
| `Sizing.applyReport`, `parked`, `exited` | A live report consumes pending work. After exit, return only its recorded flag without resizing. While running, forward the profile, requested dimensions and cell options. Signal a change on a pending recorded change, successful size change or owner change. Parked sessions do nothing. |
| `Resize.resizeTo`, `noProcess`, `marker`, `reportMarker`, `closeWake` | Match the executing report’s target to `resize_to` with the same observed terminal dimensions. A refused engine call and unchanged dimensions add no marker. Success on different dimensions adds one RESIZED with the selected axes at the current byte offset. Follow the [stream history bounds](Proof.lean) and allow one revision increment **at resize entry**. Profile application can already have incremented it. Under latest, closing the sender before the wake leaves no owner. `Resize.Example.afterClose` starts an empty stream and takes both the changed and unchanged paths through a queued report from a closed viewer. |

Compare [session.py](session.py) with the original methods and the generated files size.rs, resize_to.rs and resize_order.rs. In size.rs the observer supplies current dimensions and a resize result. It records the profile argument, touch and at most one resize call. The [slice model](Model/FunsExternal.lean) executes the iterator callbacks. Check the generated minimum, retain and both `any` predicates. Only the recording proof needs the lookup assumption. The pinned translator rejects the mutable lookup lifetime. The optimized extraction below handles the stateful control and timer closures. Check the link between taking the pending report and passing it to the timer decision: Aeneas rejects the mutable borrow in `live_mut().and_then`. Review the lock lifetime and change notification in the control caller. For example, switching from fixed 80×24 to smallest with one 65×30 viewer and `cols=88` requests 65×30 then 88×30 if the first resize succeeds. On refusal, the missing row still comes from 80×24. `V2.Size.twoMarkers` checks the successful case in the model.

Check [the control proof](ResizeControl.lean) against [the resize body](../../../crates/server/src/control.rs). Compare the span from `p.policy.is_some_and` through the report call with resize_order.rs. The [extractor](session.py) records policy, size read and report calls. Optimized MIR must expose both stateful calls. Check ResizeOrder/Funs.lean for both branches and the combined change flag. [TypesExternal](ResizeOrder/TypesExternal.lean) shares the extracted policy and profile types and models Option tags (None 0, Some 1). These are discriminants, not a memory layout.

- `ResizeControl.tick` checks the span from `let changed = pending` through `is_some_and` in [report_coalesced](../../../crates/server/src/session.rs). The timer passes the report and sender taken at wake to `apply_report`. Even after exit, the saved recorded bit can signal a change. With no report, `ResizeControl.idle` checks that the timer signals nothing. Try reversing the operands of `||`: a recorded change would skip the report. Neither theorem covers delivery.
- `ResizeControl.order` checks call order, missing axes and the returned change flag for every request and both supplied feedback flags. Try replacing `|=` by `=` in the generated Rust, or moving the size read before policy selection. Re-extract and require the proof to fail independently of the caller digest.
- `ResizeControl.policyThenAxes` composes validation, policy recomputation and an explicit report with the two actual resize calls on one reachable history. Supply an active session, a policy that requests a resize, at least one axis, room for two markers and revisions, and the next size reading. That reading must reflect the first target on success or the previous dimensions on refusal. Check `ResizeControl.Example.twoRequests` for both outcomes. The proof stops before session event emission.

In resize_to.rs inspect the full method against the [terminal observer](resize.rs). It models `NonZeroU32` (the generated library type repeats a field), supplies the engine result and records the arguments. A zero cell axis clears it; omission keeps it. The [PTY observer](entry.rs) allows either ioctl outcome. Neither can change the marker decision. The observer does not run Ghostty or model its next size reading. Recheck the actual PTY call, effect flushing, notification, touch, 25 ms scheduling, profile application and event delivery. Run `ZIG=$(mise which zig) cargo test --locked -p server --test attachments --test attach --test control` for the real paths.

### Event replay

A reconnecting subscriber needs every event after its cursor. Getting just the newest events could silently skip a session change. Check [the registry](../../../crates/server/src/registry.rs) against [the protocol](../../../PROTOCOL.md#events) and [the retention proof](Journal.lean).

Fix the limits and list every accepted frame in one server incarnation. Number them from one. A suffix fits if its count is at most limits.events and the sum of its encoded frame lengths is at most twice limits.max_frame. Let d be the fewest frames we must drop to fit and N the number emitted.

| Claim | Result |
| --- | --- |
| `Journal.initial`, `Journal.emit`, `Journal.evict`, `Journal.nextLeast`, `Journal.nextNumbers` | Starting empty, each update keeps the longest fitting suffix with exact numbers, payloads and byte count. Even the newest frame can be dropped. |
| `Journal.cursor` | Oldest and latest are (d + 1, N), including when nothing remains. |
| `Journal.subscribe` | With both parameters present, reject a subscription marked as a duplicate or a future cursor in this incarnation. Otherwise select replay from after with gap false only for this incarnation when the requested suffix fits. In every other accepted case report a gap and select no replay. |
| `Journal.retainedSuffix`, `Journal.exactFiltering` | Selecting numbers above after leaves exactly the events after max(d, after). For after ≤ N this is the whole requested suffix if and only if that suffix fits. This checks a property of the queue, not the writer loop. |

For an update require the next sequence and twice max_frame to fit u64. The count and byte sum including the new frame must fit usize **before eviction**. Cursor and subscription require N below u64::MAX. The cursor evaluates N + 1 even when the queue is not empty.

[Subscription.lean](Subscription.lean) compares the translated operations with the independent [journal model](../../../spec/V2/Journal.lean). A cut counts **publications**, not edits to the underlying sessions. The first page can already show an edit published after the cut.

| Claim | Result |
| --- | --- |
| `V2.Journal.longest`, `emptySuffix`, `continuous` | The model drops the smallest prefix meeting both limits. Oldest equals latest plus one exactly when nothing is retained. A cursor can resume exactly on the first subscription, for this incarnation, through latest, with its whole suffix retained. |
| `V2.Journal.once`, `restart`, `replayBeforeLive`, `boundaries` | A repeat gets only a page or an error. A fresh incarnation forces a gap. On continuous replay the owed suffix followed by later publications equals the full suffix at the later cut. |
| `Journal.history`, `refinesCut` | From the translated initializer, any finite list of accepted frames under the bounds below can be emitted. Its retained bytes and oldest number match the model. |
| `Journal.selection` | With either, both or neither parameter, return the model's error or the exact reply fields and replay selector. The first page is an input, including its next ID. |
| `Journal.replayCalls`, `dispatch` | Reject or reply to the same ID, then attempt the exact selected frames in order through the first failed send, if any. Install a writer once on fresh success only. The caller keeps any previous subscription. |
| `Journal.Example.replayOrStop` | After eviction, replay two frames and register. With the same cursor but a failed first send, attempt only one and leave the subscriber list empty and the flag false. The journal itself is unchanged. |

For `history` it suffices that N and twice max_frame satisfy the u64 bounds above, limits.events is below usize::MAX and twice max_frame plus each full encoded length fits usize. For dispatch leave room in usize for another subscriber. The caller supplies the existing flag; check [connection creation and forwarding](../../../crates/server/src/connection.rs) separately.

Compare [event.py](event.py) and the generated journal.rs with [subscribe](../../../crates/server/src/registry.rs) and [dispatch](../../../crates/server/src/control.rs). The adapter exposes the protected journal and subscriber vector separately. It supplies the page instead of locking sessions. It lifts the selection and the exact replay loop: Aeneas reports an internal error on the loop with registration still in the same function. The source digest pins the whole subscription. Selection returns the live `first` flag to the registration branch. Check for other bindings used across the split. Check that the only explicit return inside the loop exits subscription with false, and the only writer clone goes into the subscriber vector. Clones share the real queue; calls on a discarded clone would not reach the observer. Charon must resolve the deque filter to the trait default. Check the translated predicate, iterator, vector clone, first-send failure, registration push and caller `|=` in Model/Funs.lean.

[Library models](Model/FunsExternal.lean) assume an empty default deque, ordered iteration, string equality and cloneable writer identity. The filter threads iterator and predicate state. The mutable writer observer records calls instead of sending. Its remaining tokens count successful replay sends before the first refusal. Rejections preserve the error code and message. Check both literal messages with `Journal.diagnostic` and the future-cursor message against the guarded format string. The adapter models unsigned decimal display for the two translated arguments. This checks neither locking nor delivery. An oversized reply can become an error after the decision without undoing subscription. The gate, numbering inside the encoded frame, page construction and later fan-out are separate obligations. Run [the event tests](../../../crates/server/tests/events.rs) and [status journey](../verify-clankermux/features/status.md) on the real connection.

### Reply limits and error destinations

The limit applies to the JSON body. Unless the writer is already closing, a normal offer charges the selected frame, including its header, not the rejected reply. [Budget.Example.substitution](BudgetExample.lean) sets a synthetic limit of 54 bytes. A 55-byte subscription reply selects a 68-byte `limit_exceeded` error. The replacement message makes the body **75** bytes. Rust does not recheck that last frame. The queue accepts 85 bytes and the subscriber is installed. This is a proof input, not a supported CLI setting or an end-to-end handshake. The catalog advertises only `invalid_request` for `subscribe`; the writer can still replace an oversized reply after dispatch.

[Budget.Example.stillSubscribed](BudgetLate.lean) uses a 1024-byte cap and a parked session with a 900-byte argument. The 1184-byte reply becomes a 68-byte error. The writer charges 78 bytes. With one successful send available, the next fan-out still sends to that subscriber and keeps it. The event bytes and acceptance are inputs, not proof of delivery.

[Budget.Example.refusal](BudgetExample.lean) uses the default frame limit. A request for event 42 with latest 0 and the current incarnation keeps the signed ID −7. The receiver refuses the 84-byte error body and its header. The writer still charges 94 bytes, with nothing pending and no new subscription. Compare the compact JSON from `substitution` and `refusal` with [typed Rust frames](verify-wire.rs) in [the discovery check](DiscoveryExamples.lean).

Compare [budget.py](budget.py) and gate.rs with [connection.rs](../../../crates/server/src/connection.rs). The [connection guard](gate.py) covers the writer methods and `Connection::fatal`. The adapter returns the arguments of the selected encode call and distinguishes `send_last` from `send`. Check Gate/Funs.lean for header subtraction, both comparisons, request ID, channel, code and replacement message. Check the literal and formatted diagnostics in [event replay](#event-replay) separately.

| Claim | Check |
| --- | --- |
| [Budget.routes, Budget.reports](Budget.lean) | Fatal errors use the final send on channel zero with no ID. Request errors keep the ID on channel zero. Attachment errors keep the channel and omit the ID. A reply at the limit fits. |
| [Budget.rejected](BudgetTraffic.lean) | Invalid subscriptions preserve the prior flag and subscribers. The writer selects the exact diagnostic or fallback and attempts the same queue operation as for a reply. |
| [Budget.subscription](BudgetTraffic.lean) | The translated page loop and journal supply the sessions and publication cut. The result matches the discovery schema exactly when each session does. Only a first call adds a subscriber. Match the actual send, writer key, queue count and selected bytes to one step of the [writer history](#writer-pressure-and-delivery). Neither substitution nor enqueue refusal undoes registration. |

Supply valid ordered session rows, compact session lengths, journal bounds, physical writer identity, queue state and receiver result. Use compact UTF-8 JSON in field order, a body length representable by u32, and frames and queue arithmetic that fit usize. The proof of frame selection uses the observed lengths. The page and rejection proofs require the complete observed frames, including the header and the unchecked fallback if reached. It does not prove Serde, arbitrary oversized values, a simultaneous session snapshot, locking, or that a peer reads a frame.

In a disposable copy, change `>` to `>=` in `Writer::reply`. Expect the connection guard to stop extraction. After reviewing the changed digest in that copy, re-extract Gate and expect `Budget.reply` to fail at equality. Restore the comparison and the original guard. Run the [limits tests](../../../crates/server/tests/limits.rs) and [event tests](../../../crates/server/tests/events.rs) separately.

### Writer pressure and delivery

[Writer.py](Writer.py) extracts the decisions in [connection.rs](../../../crates/server/src/connection.rs). Compare writer.rs and WriterModel/Funs.lean with both send paths, the high-water recheck, one receive and write, and the shutdown branch. The adapter exposes atomic reads, channel and socket results, overflow selection and timeout outcome. Check the order of charge, overflow notification and send, and the return on failed write before any credit or finish.

| Claim | Check |
| --- | --- |
| `WriterProof.wireBytes` | Projecting the encoded frame into the queue preserves every byte and its position. |
| `WriterProof.offer`, `overflowAccepted`, `last` | Ordinary sends charge the entire encoded frame before attempting enqueue. Crossing 256 KiB plus four times max_frame closes the writer and signals overflow, but that send can succeed. A final frame closes once without a charge. |
| `WriterProof.recheck`, `write`, `shutdown` | Wait above 256 KiB. A successful ordinary write credits its length and requests a wake at or below the threshold. Selecting overflow skips the flush attempt. |
| `V2.Writer.Traffic.accounted`, `noReopen`, `WriterProof.repeated` | Count repeated calls separately on one physical queue. Accepted frames occur in order among writes and pending frames. A refused send can leave a charge. A closed receiver can drain the earlier prefix but accepts nothing new. |
| `WriterProof.replayRefusal` | Replay two or more retained frames with one successful enqueue before refusal. The [journal](Subscription.lean) attempts exactly two frames. Only the first is pending, but both count toward queued bytes. |

Use a single serial order per physical writer, including calls from its clones. The list of tracked calls can omit other producers on that writer. `pending` means accepted but not successfully written. It includes the head after a failed socket write, even though the receiver already removed it and will not retry. Match observed counts, frame bytes, closing state and channel outcomes. The queue starts empty. Keep the counter plus each frame length and the overflow threshold in usize. The replay example starts at the replay loop, after the reply. It assumes the reply has drained and the writer has no outstanding charge. The journal byte limit keeps the two replay frames below the overflow threshold. The proof does not establish that competing atomic operations act as one step, that Tokio wakes a task, or that a peer receives a successful write.

In [the writer proof](WriterProof.lean), replace each projected byte with zero or reverse the byte list. Either edit preserves the charge but must fail `wireBytes` for a frame such as [0, 255]. Restore the projection.

In a disposable copy, change the overflow comparison in `Writer::send` from `>` to `>=`. Expect the source guard to stop the run. Regenerate just the WriterModel block from the changed connection.rs in a fresh check directory with the same dependencies. The offer proof must fail at equality. Restore the source and rerun the full check.

### Reconnect after more writes

A resize can make a cursor too old even if every byte is available. Compare [OPEN, resume_session and pull](../../../crates/server/src/attach.rs) and the [live cursor](../../../crates/server/src/session.rs) with reconnect.rs and [the proofs](Reconnect.lean). [session.py](session.py) extracts the live expression alongside the viewport decisions, guarding the rest of session.rs once. [turn.py](turn.py) combines that expression with the resume projection, future-marker guard, retention expression and pre-loop gap branch. Inspect the omitted code when a digest changes. Continue means only that the gap check passed.

| Audited claim | What it checks |
| --- | --- |
| `Reconnect.liveCursor`, `Reconnect.openGate` | With room for a viewer, a missing or foreign resume gives no candidate. A matching one above the latest marker at OPEN gives InvalidRequest. Otherwise keep both coordinates. |
| `Reconnect.decisions` | Given any byte and a nonfuture marker, resume passes exactly when the byte and marker suffixes are complete. The pull gap check tests loss, not future bytes. |
| `Reconnect.endReady`, `Reconnect.growth` | The live end is ready. From any ready pair, arbitrary successful appends and marker writes on the same stream preserve alignment, not necessarily retention. |
| `Reconnect.afterWrites` | At the same later observation of that stream, resume passes exactly when pull would not signal a gap and exactly when the cursor is ready for another batch. |

Start at the live end or use the Ready result of replayBatch, not an arbitrary client cursor. Keep the limits fixed and require byte totals to fit u64 at observation. OPEN checks the marker before viewport changes. Resume and pull can observe different states: apply the theorem anew after intervening writes. Rebuild the pending iterator and check frame bounds separately. No claim about scheduling, parked sessions, snapshot choice, locks or transport.

### Frame ordering

Check [Task::pull](../../../crates/server/src/attach.rs) against [stream frames](../../../PROTOCOL.md#stream-frames). Both [native](../../../crates/client/src/attachment.rs) and [web](../../../web/packages/clankermux/src/client/attachment.ts) clients require each marker at the current byte and in sequence. A retained cursor need not be aligned. After `A`, resize, `B`, cursor (2,0) can pass retention even though the unseen resize is already a byte late.

| Audited claim | What it checks |
| --- | --- |
| `frameLimits` | The pull budget starts at 65,536 bytes. The [offset](../../../crates/proto/src/frame.rs) consumes eight bytes of the output payload limit. |
| `iteratorView`, `iteratorTake` | Wrapping and peeking preserve the remaining marker list. Conditional removal takes the head exactly when its offset is at or before the cursor. |
| `peekOffset` | Get the next marker offset, defaulting to the end. |
| `exitCopies`, `exitRecordCopies` | The server copies the exit code or signal unchanged. The observation adapter also copies the complete EXITED record, including sequence and offset. |
| `drainMarkers` | The inner loop appends every due resize or exit in order, with channel, tag and full payload. It advances the marker cursor and leaves future markers untouched. |
| `pullOutput` | A continuing turn appends one nonempty output at the current offset. Its two pieces join to the original bytes up to the nearest of the stream end, next marker, frame limit and budget. The cursor and budget change by exactly that length. |
| `frameStep` | For any ring split, start with the actual marker suffix. Preserve the frame prefix, drain due markers, then stop exactly at the end or zero budget. Otherwise advance. The new cursor remains aligned and retained. The remaining iterator matches a fresh query at that cursor. |
| `FrameExample.linkedSteps`, `FrameExample.exitStep` | Apply the theorem twice. Carry the prefix, iterator, cursor and budget forward after a three-byte slice and a two-byte slice. Also check an exit with status 7 at the end. |

`Ready` requires retention, a marker cursor no later than the latest, and alignment: seen markers lie at or before the next byte, unseen ones at or after it. The theorem allows any remaining usize budget. The payload limit must exceed eight. The byte total and the cursor plus the smaller of the chunk limit and budget must fit u64. Rust adds before clamping. The vector must have room in usize for the prefix, all unseen markers and one output. Recheck those bounds for each turn.

[The adapter](entry.rs) observes the frame vector before serialization. Check generated turn.rs against attach.rs. [turn.py](turn.py) takes the end and chunk calculations and the loop body from the source. An original break returns stop. The inserted return sits outside the body’s scope so it observes the bindings that would start another turn. If the context hash changes, review the entire pull method before updating the hash, especially the initial frame list, marker query, coalescing peek and budget. Check the generated `Task.pull`, `Task.pull_loop.body`, both closures and `proto.frame.OUTPUT_OFFSET_LEN`.

The pinned Aeneas cannot translate the nested borrows across the outer loop or the recursive Serde traits. The adapter substitutes typed frame descriptions for encoder results. It preserves the tag separately from the body and keeps both byte slices. The proof covers the ordered vector, not discarded calls, serialization, the outer loop, coalescing or delivery. For those boundaries run [the attachment checks](../verify-clankermux/features/attachments.md).

### A batch of turns

[BatchRun](Batch.lean) connects calls to the translated turn on one fixed stream. A continuation passes the returned task, vector, marker iterator and budget directly to the next call. This checks their composition, not the Rust back edge. Compare with the loop in attach.rs after any change.

Let D be the smaller of the remaining bytes and the remaining budget. Start with a retained, aligned cursor and a payload limit above eight. Both the total byte count and the starting offset plus the entire remaining budget must fit u64. The prefix length plus the number of unseen markers plus D must be strictly below usize::MAX. These bounds leave room for one output per byte and the final marker drain.

| Audited claim | What it checks |
| --- | --- |
| `replayBatch` | A run stops within D+1 turns. It consumes exactly D bytes and all unseen markers through the resulting offset, including ties. The marker suffix, cursor, budget, channel, frame limit and prior frames all agree with that result. |
| `batchUnique` | Any two runs from the same inputs stop in the same number of turns with identical results. |
| `FrameExample.batchWitness` | The same history yields a complete batch, a stop on a resize, and just the second resize with zero budget at a partially seen tie. |

Read `Consumes` independently of the sender. Each output must start at the expected byte and consume a nonempty prefix within the payload limit. Each marker must match the next full record at the current byte. No frames, bytes or expected markers can be left over. This checks descriptors before serialization. It does not check client code or prohibit writes after exit.

### Exit across batches

[Protocol v2](../../../spec/V2/Finality.lean) defines [stream finality](../../../PROTOCOL.md#stream-finality). The check runs [the export comparison](../../../spec/check.sh), then imports that same Lean module into [the replay proof](Finality.lean). `V2.run_append`, `V2.exitIsFinal` and `V2.validStream_of_exitIsFinal` describe the rule, not the Rust implementation.

Check one successful OPEN on one connection and channel. `Replay` chains successful translated writes, gap decisions and batches. A pull starts with the actual pending iterator and the batch bounds above, except that alignment is unnecessary. The next call gets the returned task, not a new cursor. A gap permits a fresh live cursor after intervening writes, not a new attachment. Stopping needs no exit.

| Audited claim | What it checks |
| --- | --- |
| `Finality.admitted`, `retainedTurn` | A successful resume with a nonfuture marker satisfies the retention bounds. The translated turn drains even overdue markers before advancing. |
| `Finality.turnFinality`, `Finality.stoppedAtExit` | A fresh exit leaves both cursors at the end, no pending marker and no continuation, even with zero budget. |
| `Finality.batchFinality`, `Finality.noGap` | Each successful batch preserves its prefix. After exit, another batch adds nothing and the gap check says to continue. |
| `Finality.replayFinality`, `Finality.exitIsFinal` | Concatenate just the new descriptors across any finite chain. Every channel, tag and body variant matches the projection, which satisfies `V2.validStream`. No descriptor follows an exit. |
| `Finality.Example.replayWitness`, `Finality.Example.afterGap`, `Finality.Example.overdue` | Pull A, then B with a resize and exit 7 tied at byte two, then nothing. After a gap, capture a resize in the new cursor before pulling the exit. Separately, resume at (13,0) despite missing resizes at 5 and 10. |

**Source premise.** Keep the full byte and marker history from `Reachable`, even after eviction. `Legal` requires each exit to be the last marker at the final byte. Allow appends, resizes and exit only while running. This constrains the source, not the emitted frames. The clients still need alignment for continuity. The proof doesn't partition real traffic into instances, verify snapshot contents or cover the async loop, serialization, queues or delivery.

Recheck the writers under the session lock. [Create](../../../crates/server/src/registry.rs) and [interactive run](../../../crates/server/src/registry/runner.rs) call `ended` only after `Output::wait` joins the reader and child wait, including termination and the supervised drain cutoff. The reader alone calls [Session::output](../../../crates/server/src/session.rs). `Session::end` adds the exit. Check `running()` on [open](../../../crates/server/src/attach.rs), [policy and resize](../../../crates/server/src/control.rs) and attachment removal, and the exit check in `apply_report` for delayed reports. Storage alone does not enforce the seal.

### From a terminal read to the last marker

Check the [source history](../../../spec/V2/StreamSource.lean) against [stream construction and writes](StreamSourceProof.lean). The [projection](StreamSource.py) checks the enclosing Rust methods before taking the live initializer and append. It leaves terminal effects and allocation failure outside the model.

| Audited claim | What it checks |
| --- | --- |
| `StreamSourceProof.create`, `refineWrites` | Start with the configured byte and marker limits. Every accepted output extends the byte history. A successful resize with a changed grid adds a marker at the current byte. |
| `StreamSourceProof.joined`, `driven` | For a completed [drain](OutputLog.lean) without intervening resizes, construct the writes from the observed chunks. Each targets the same handle as the final callback. The history contains exactly the drained bytes and a single exit at their end. |
| `StreamSourceProof.drained`, `sealed` | Allow successful resizes between the ordered output calls. The projected end records the final callback's exit value and supplies a legal history for replay. `Writes` admits no later action. |
| `StreamSourceProof.Example.failedLog` | After a failed log write, the full history records bytes 255 and 0, a resize to 90 by 30, then byte 65. The deadline excludes 66 and the TERM marker follows the third byte. Retention still depends on the limits. |

Use one live handle and a finite scan. Match the log configuration, preserve the output chunks in order, and supply successful running checks and resize calls for interleaved resizes. In both cases, the number of chunks and resizes together must fit usize and u64 with room for the exit. The number of bytes must fit u64. Constructing all writes without resizes also requires the byte total to fit usize.

`Writes` permits output only before exit. `Session::output` itself does not check for exit. [Life.finish](Life.lean) projects the stream with revision zero and no pending notices. For an arbitrary live session, check the revision and notice bounds in `Life.close`. The join does not establish pointer identity or prove that scheduling, locking or every caller enforces this order.

In a disposable copy of `Session::output`, make the append drop single-byte chunks. Run `StreamSource.py` separately on the scratch inputs and require it to stop. To test the proof separately, make that change in the generated `source.rs` just before Model extraction. Require `StreamSourceProof.output` to fail, then restore and rerun.

### Exact replay from a genuine cursor

[Stream.lean](../../../spec/V2/Stream.lean) keeps the full byte and marker history. A genuine cursor can split markers tied at its byte offset, but it cannot skip a marker ahead of it or owe one behind it. This is a property of the cursor, not a new check on OPEN. The history containing `hello` and exit 7 illustrates why: (0,0) replays both, (5,1) owes nothing, and a fabricated (0,1) can pass retention without being genuine.

Check these claims in [StreamProof.lean](StreamProof.lean):

| Claim | What to check |
| --- | --- |
| `storage`, `cut`, `select` | The ring and markers are suffixes of the history. The live cursor is genuine. With a nonfuture marker, the resume predicate also checks the upper byte bound; the later GAP check only tests for loss. The cut here belongs to that observation, not to the later snapshot attempt after rejection. |
| `enabled`, `batch` | A retained genuine start admits a bounded run. Every completed batch consumes the smaller of the remaining bytes and the budget and drains all ties at the new offset. Only fresh descriptors count. |
| `replay`, `extend` | The actual returned task feeds the next pull. Between pulls the source may grow. From the same start to the same finish in the same history, bytes and full marker records agree even if frame boundaries differ. |
| `Example.reconnect`, `Example.growing` | The five bytes and exit 7 come from a translated run. The second example pulls a zero byte and resize, then byte 255 and signal TERM. |

The [batch bounds](#a-batch-of-turns) and [source assumptions](#exit-across-batches) still apply. `Segment` ends at a discontinuity: take the new cut before proving the next segment. `V2.History.Delivers.interrupt` splits at a complete descriptor, not inside a frame. Neither a completed batch nor a prefix proves enqueue, delivery or client application.

### Closing an attachment

Compare [CLOSE and removal](../../../spec/V2/AttachmentEnd.lean) with the [proof](AttachmentEnd.lean). The [extractor](AttachmentEnd.py) checks four whole files. Review the cuts and the callers before updating their digests.

- `received` checks the first observation, including disconnect, and the removed flag. For the supplied queue, apply the translated surplus decision in order: retain every error unchanged, discard every later close. The model has one winner if that first observation ends the attachment. The Rust receiver itself accepts any queued error. Check the senders separately: duplicate OPEN, malformed VIEWPORT and invalid sizes end it. Read-only, not-running and input-overflow errors should bypass this queue. The error projection is a parameter, not a wire-code proof.
- `detached` checks the UTF-8 byte limit before lookup. It uses [Life.get](Life.lean), then the extracted predicate in a first-match scan. On a miss it checks the extracted error code. The session ID and reason must fit the string model's u32 byte bound. [Pages.deref](PagesCopies.lean) relates the borrowed reason to the request. An expired weak sender means success without a send. For a live sender check both tokens: the registry attachment ID, not the frame channel, and the sender returned by the upgrade. [Printable text](../../../spec/V2/Printable.lean) replaces C0, DEL and C1 controls with question marks. Assume valid Rust strings, Rust character iteration and the library classification of controls.
- `gate` checks stopping first, then uses `Life.get` to distinguish a missing session from a running one. `requested` checks the running error and the removal plan after lookup. An empty or fully finished audience retires immediately. Check both paths against the configured grace period in milliseconds, modeled in nanoseconds. Supply separate observations for the initial finished check and the later sweep: a flag can change between them. `cleanup` uses [Life.dispatch](Life.lean) with its stream and revision bounds. For automatic removal it checks the deferred ID at expiry. `elapsed` checks the stopping gate after the deadline. `retired` compares the immediate plan with the new slot, the park deletion request and the close attempts at removal time. See `Life.afterRemoval` for subsequent lookup and follow. The model's `rejoin` example includes a new attachment at expiry.
- Supply faithful session and sender tokens, finished loads and weak upgrades at each observation. The projection records attempts, not successful sends. It replaces locks, atomics, channel operations and time with values or traces. The adapter guards the surrounding dispatch. It does not translate error formatting, lock acquisition, scheduling, timer progress or mailbox closure. No proof of address identity, channel reuse, delivery, log retention on disk or client behavior.

In separate scratch runs, collapse the attachment ID into the sender token, keep surplus closes, search for the wrong ID or change the grace unit to seconds. Require the corresponding selection, drain, lookup or timing proof to fail. Also challenge the source guard independently before re-extraction.

### Native bootstrap dispatch

A resize during history replay can invalidate the remaining pages. Check that the native client holds that resize and later output in order, then attempts the held frames only after finishing the snapshot. Compare [the Rust receiver](../../../crates/client/src/attachment.rs), [the model](../../../spec/V2/Client.lean) and [the proof](Bootstrap.lean).

- `Bootstrap.firstOutput` dispatches an OUTPUT with no held frames. `Bootstrap.buffered` checks RESIZED, EXITED and any later stream frame. Assume the held charge matches the payload lengths plus native frame widths and fits 4 MiB. Each new cost must fit usize. Exactly 4 MiB is accepted. Overflow ends the attachment without appending the new frame.
- `Bootstrap.finish` checks the supplied terminal presence, page drain result, FINISH, terminal transfer and session status. For SNAPSHOT_END, supply FINISH and transfer as observed **after** draining pages. The source digest guards that order: the decoder observer does not update FINISH during the drain. `Bootstrap.rejectedEnd` checks that a failed finish leaves the receiver in Opening without dispatching held frames. `Bootstrap.unexpectedEnd` rejects an END outside bootstrap without changing the receiver. Check `Bootstrap.completedExit` with an already exited session: a nonempty held list then fails before stream dispatch.
- `Bootstrap.replayQueue` starts with an empty buffer, takes a marker and an arbitrary sequence of stream frames within budget, and runs SNAPSHOT_END. Supply a completed decoder, non-exited session and empty attempt log. On success all held frames reach the stream observer in order. On error include the failed attempt but nothing later. `Bootstrap.Example.replay` queues RESIZED and two OUTPUTs and checks success and failure on the second attempt.

[accept.py](accept.py) copies the state, end methods and relevant handle arms into client.rs. Compare both extracted files with the originals. Check Held/Funs.lean for the mutually recursive handle and held loop. The observer records each whole frame passed to stream, can fail at a supplied one-based index and leaves the receiver unchanged. These are dispatch checks, not proofs of stream effects, an EXITED transition inside stream, VT writes, action delivery or decoder behavior. See [native cursors](#native-cursor-checks) for the separate cursor checks. Error text is erased.

Check FrameLayout/Funs.lean against `size_of::<Frame>()` using the copied [Frame](../../../crates/client/src/connection.rs). Only that extraction evaluates constants. [ByteWidth](Library.lean) uses [this checked result](Held/FunsExternal.lean) for the frame type; `Bootstrap.limits` checks 40 bytes on the pinned x86-64 build. The model accepts a width parameter. This is not a portable ABI guarantee or a bound on allocations. [The type aliases](Held/TypesExternal.lean) share Resume and Exit with Model.

In disposable copies replace `>` by `>=` at the cap, let later output bypass the held list or ignore a recursive error. Re-extract client.rs and require the proof to fail. Run `ZIG=$(mise which zig) cargo test --locked -p client --lib attachment` for the decoder and actions. A screen can already be visible before SNAPSHOT_READY. Check the browser separately; it charges a different frame overhead.

### Native CLOSED under pressure

On a full attachment, replacing a received `CLOSED detached` with `ERROR too_slow` can make the CLI reopen a session. The client keeps the detached reason in the existing loss slot. This does not recover from an earlier lost OUTPUT.

- [DetachProof.conforms](DetachProof.lean) checks the [nonzero channel branch](../../../crates/client/src/connection.rs) against [the dispatch rule](../../../spec/V2/Detach.lean). Start after the lock and the connection-ended check with one active registration. Supply a sender result: admission preserves the whole frame, a closed sender gets no end attempt, and Full tries one terminal on the same sender. All three remove the registration without sending CLOSE. Check [the slot and send observers](observe_route.rs) against the original channel lookup, `tx.send` and `tx.end`. The charge passed to `send` excludes the queue's own overhead. This does not prove the sender result, delivery or what the CLI does.
- [route.py](route.py) extracts the CLOSED path. [accept.py](accept.py) guards the surrounding source, including the omitted Serde attributes and helper. Check the registration before and after the call. A Closing entry gets removed without another offer; an absent or different key gets no attempt. The ERROR decoder is unreachable for this claim.
- [The adapters](Delivery/FunsExternal.lean) check UTF-8 and take an input-indexed object decoder. A valid detached result requires the exact reason and an absent or string message. Other results keep the loss frame. Check `loss_frame` against the 74-byte compact loss encoding. The proof supplies the [compact codec](../../../spec/V2/Json.lean); it does not verify Serde.
- Aeneas cannot translate the second mutable slice borrow. Compare `overflow_frame` with `rewrite` in delivery.rs: the writer observes the remaining extent, original typed fields and bytes before each attempt. [DetachProof.Bounded.retry](DetachProof.lean) permits any bounded partial first write. The second call must start at byte zero with the message removed. The output is truncated to the successful bytes, even after a longer failed prefix.

In a disposable delivery.rs, set the sender identity in `end` to zero, keep a terminal registration or omit the retry reset. Re-extract and require the proof to fail. Run `cargo test --locked -p client detached_reaches_a_full_attachment_after_its_output` against the actual queue and codec.

### Native cursor checks

Does a batch advance the native client to the same position as the server? Compare the [attachment](../../../crates/client/src/attachment.rs) and [connection](../../../crates/client/src/connection.rs) with [accept.py](accept.py), the generated accept.rs and [the proof](Native.lean). Check the stream dispatch, output guard and increment, both marker calls including error propagation, and the entire check_marker. The digest also covers discarded operations and client tests. Parsing has already succeeded. Assume the omitted terminal operations succeed without changing the cursor.

| Claim | Result |
| --- | --- |
| `Native.output`, `Native.outputDesync` | At the expected offset, advance by the full byte length if the sum fits u64. At any other offset return Desync with the cursor unchanged. |
| `Native.checkMarker`, `Native.resized`, `Native.exited`, `Native.resizedDesync`, `Native.exitedDesync` | Require the next marker and the current byte offset. Advance only the marker. Otherwise return Desync unchanged, provided the old marker is below u64::MAX. |
| `Native.consecutive`, `Native.consume`, `Native.acceptsBatch` | Under the batch bounds, starting from the actual pending iterator and a matching cursor, every appended description passes. The final byte offset and marker equal the server's. The incarnation stays unchanged. |

The single-frame claims allow arbitrary unused payloads and header metadata. For the batch, Accepted threads successful translated calls. It requires matching tags and bodies, joins both output pieces in order and supplies placeholders for unused fields, including the raw payload and length. Desync text is discarded. This does not check wire parsing, channel routing, terminal effects, delivery or lifecycle. In particular, it does not promise rollback if resize fails or that a client can resume after exit.

### Defaults and constants

Compare [Limits.lean](../../../spec/V2/Limits.lean) with the [default limits](../../../PROTOCOL.md#limits). Inspect Wire/Funs.lean for the translated `Limits::default`, including its checked multiplications. [Constants.lean](Constants.lean) proves `Limits.defaults` for all 16 fields and `version`, `header`, `offset` and `tail` for the wire version, header length, output prefix and tail byte limit. [capV2](Proof.lean) reuses `markerCap` in the stream translation for every u64 and the target usize bound.

The default frame budget fits the length field and allows both the client control budget and an output offset with data. This does not bound encoded replies, CLI overrides or arbitrary library settings. Check [server configuration](../../../crates/server/src/lib.rs) and [the welcome message](../../../crates/server/src/connection.rs) separately. Keep the [independent default vector](../../../crates/proto/vectors/limits.json).

In a scratch copy increase one field of [the Rust default](../../../crates/proto/src/limits.rs) by one. Require `Limits.defaults` to fail and restore. Change `TAIL_MAX_BYTES` alone and check `Limits.tail`. Alter the header or default table in PROTOCOL.md alone: `cargo xtask protocol --check` must reject both. Restore and rerun.

### Limits advertised by serve

Run `clankermux serve --help` and compare [ServeArgs and serve](../../../crates/clankermux/src/main.rs) with [the rules](../../../spec/V2/Settings.lean). Only three server options set limits. With `--ring 2KiB --scrollback 0 --remove-grace-ms 7`, expect 2048 bytes, zero bytes and seven milliseconds in WELCOME. The HELLO timeout stays at 10000 milliseconds. Check all 16 fields, not just the three that changed.

- [Settings.bytes and ring](Settings.lean) start with a raw string of at most 2^32−1 UTF-8 bytes. Try ` 002 KiB `, `0 mb`, `+1`, `1_2` and `١kb`. Only the first two give byte counts. The parser trims Unicode whitespace, takes a nonempty run of ASCII digits as a u64, then trims and ASCII-lowercases the rest. Compare binary `m` and `mib` with decimal `mb`. The product must be below both 2^53 and usize::MAX. Only ring rejects zero. Grace accepts any u64, including integers not exactly representable in JavaScript.
- `configure` works from arbitrary initial fields. `serve` starts with the [server defaults](../../../crates/server/src/lib.rs), requires successful size parses for supplied options and establishes the CLI bounds. `library` starts with arbitrary [Config](../../../crates/server/src/registry.rs) and makes no such guarantee. Both join the [handshake](Conn.lean) for a decoded v2 HELLO, a bounded engine and a small scope. They check the original deadline and all advertised values. The 16 u64 fields satisfy the [WELCOME sender shape](../../../spec/V2/Discovery.lean) premise even for a library configuration. This checks the projected object, not timer execution, allocation, enforcement, serialization or delivery.
- Inspect [settings.py](settings.py) and the generated gate.rs. Direct extraction fails on the string pattern trait. The adapter lifts `str::find` to an opaque generic function but keeps its closure. The [library contracts](Gate/FunsExternal.lean) invoke the translated predicate and count UTF-8 bytes. Check the assumptions for whitespace, decimal conversion, case, split boundaries and successful allocation. The adapter lifts the suffix match only for literal products and a single invalid-unit return. It drops error text and copies the limits initializer and assignments. Supply each package's version as a separate string. The CLI replaces the server crate version before constructing the registry. Review the direct handoff from `Cli::parse()` to `run`, clap binding and successful registry setup separately. Check `ok_or_else` in [Library.lean](Library.lean): it calls the error closure only for None.

In a disposable checkout change the grace assignment to write `hello_timeout`. Require `configure` to fail. Change only `"kb"` to scale by 1024 and require `multiplier` to fail. Swap the parsed ring and scrollback before `run`, then separately shadow `MAX_JSON_INTEGER` with a smaller local constant inside `parse_byte_size`. The guard must reject both. The constant would be out of scope in the extracted arithmetic helper. Invert the digit predicate and remove the suffix trim separately. Review each digest change for scope and evaluation order before updating it in scratch. Both changes must fail the parser proof. Replace the `"g"` arm with an early `return Ok(1024 * 1024 * 1024)` and leave `"gib"` alone. The adapter must reject it: the early return would bypass multiplication for `2g`. Restore and rerun.

### Binary frames

Compare [frame.rs](../../../crates/proto/src/frame.rs) with [framing](../../../PROTOCOL.md#framing) and [stream frames](../../../PROTOCOL.md#stream-frames). Inspect Wire/Types.lean and Wire/Funs.lean. Charon reads the copied proto crate directly for these checks. This reaches the private header writer and avoids translating the parser through dependency metadata. Compare both translations to [Wire.lean](../../../spec/V2/Wire.lean). It defines the tags, classes and structural parser without importing Aeneas or Rust.

Trace the callers separately. [Connection::receive](../../../crates/server/src/connection.rs) checks direction, channel and JSON body limits. Both `encode_parts` and `encode_json_frame` call the header writer. The [WebSocket server](../../../crates/server/src/ws.rs) checks a complete message with `parse_frame` but slices the payload again. The stream decoder in frame.rs calls only `parse_header`. The [native attachment](../../../crates/client/src/attachment.rs) uses `parse_output` on the resulting payload.

| Audited claim | What it checks |
| --- | --- |
| `Lookup.lookupByte` | The [optimized lookup](Lookup.lean) returns the kind specified by `V2.decodeTag` for every byte, including None on unassigned bytes. |
| `frameDirection`, `frameChannel`, `frameEncoding` | Every frame has the expected sender and payload kind (JSON, raw or empty). Every u32 channel passes exactly when its class allows it. ERROR is server JSON on both control and attachment channels. This does not check enforcement by callers. |
| `protocolTags`, `listedTags`, `listedKinds`, `Lookup.allKinds` | The [constructor maps](Wire/Tags.lean) are inverses. Both translations agree with every v2 byte assignment. ALL lists exactly the 19 types in protocol order. |
| `encodeHeader`, `encodeHeaderV2` | For all types, channels and lengths the writer returns the tag, zero flags and two little-endian u32s, in ten bytes. |
| `parseHeader`, `parseHeaderV2`, `headerRoundTrip` | Any ten bytes give the exact header or error. Flags do not matter. Unknown tags fail first. A known tag fails only if the declared length exceeds the limit. Parsing the writer's result recovers every field within the limit. |
| `parseFrame`, `parseFrameV2` | For every message and limit the parser checks the complete header before comparing the declared and actual payload lengths. Success preserves every payload byte. |
| `parseOutput`, `parseOutputV2` | Fewer than eight bytes give None. Otherwise the first eight bytes give the little-endian u64 offset and all remaining bytes are returned, even if empty. |
| `outputExample`, `missingOffset` | Channel 0x04030201, flags 255 and a nine-byte payload at the limit give offset 0x0807060504030201 and byte A. A one-byte payload can pass framing but lack an offset. |

The audited Aeneas lemmas `BitVec.toLEBytes_getElem_testBit` and `BitVec.fromLEBytes_getElem` specify bit order: bit j of byte i is bit 8i+j of the word. Check `Short` before `UnknownType` before `TooLong` before `LengthMismatch`, including the exact error fields. This precedence comes from Rust, not a requirement on other implementations.

Default MIR fails on lifetime constraints in `FrameType::from_u8`. Optimized MIR works for lookup but not for the full parser. Translate the same proto source twice. Read OptimizedWire/Funs.lean: the generated predicate and Copied.next must feed [the default search](OptimizedWire/FunsExternal.lean), which threads iterator and predicate state. Check the warning about the missing find trait field in OptimizedWire.log. Confirm in OptimizedWire.llbc that Copied uses the trait default, not the excluded slice override.

Compile [the optimized types first](Wire/TypesExternal.lean) so Lean assigns distinct names to both generated discriminant instances. The [ordinary parser adapter](Wire/FunsExternal.lean) calls the translated optimized lookup and converts the result by constructor. `joinedLookup` proves this call agrees with the v2 decoder. The proofs trust extraction at both MIR stages, not a theorem about compiler equivalence.

[The Rust probe](verify-wire.rs) checks the real lookup against ALL by discriminant for all 256 bytes on each run. Don't accept the Lean results without it. The [shared contract](Library.lean) handles the option residual. The [wire model](Wire/FunsExternal.lean) checks a split at the supplied index using Aeneas's slice split.

Compare [Output.lean](Output.lean) with [the payload contract](../../../spec/V2/Output.lean). Inspect `encode_output` and `parse_output` in Wire/Funs.lean. `writeOffset` and `readOffset` relate the library conversions to the eight low-to-high bytes. `encodeOutputV2` covers any u64 and body when the prefix and body fit usize and allocation succeeds. `outputRoundTrip` recovers the exact offset and input bytes from that translated writer. Check [the shared library contracts](Library.lean): borrowing a shared reference returns its value and slice concat borrows the parts in order and clones each byte. Only model successful byte allocations. This helper builds payloads for [fixtures](../../../crates/client/tests/finality.rs), not frames for the server.

These claims do not check whether callers enforce direction or channel rules. JSON contents and the complete output writer are outside the proof. Aeneas rejects nested borrows in `encode_parts`. Run `cargo test --locked -p proto` for the [vectors](../../../crates/proto/src/tests.rs) and [properties](../../../crates/proto/src/props.rs). The Rust probe checks a concrete example: channel 0x04030201, offset 0x0807060504030201 and data abcd at three different splits must give `94 00 01 02 03 04 0c 00 00 00 01 02 03 04 05 06 07 08 61 62 63 64` in hex.

### Standard padded base64

[Progress](../../../crates/server/src/log.rs) encodes output, [the CLI](../../../crates/clankermux/src/main.rs) encodes input and [send](../../../crates/server/src/control.rs) decodes it. [The rule](../../../spec/V2/Base64.lean) accepts exactly the standard padded encoding. For example, bytes 251 and 255 give `+/8=`; `+/9=` differs only in unused bits and must fail. `decode_encode` and `decode_iff` apply to all byte strings and all candidate encodings.

[The check](check.sh) checks both direct, non-dev dependencies against Cargo's chosen artifact and pins its source tree, edition and features. Follow the locked source in base64-src from engine/mod.rs through encode.rs. Verify that engine/general_purpose/mod.rs uses PAD and alphabet.rs supplies the standard alphabet and padding byte. Inspect B64/Funs.lean for the actual checked arithmetic, range iteration and slice writes.

| Claim in [Base64.lean](Base64.lean) | Result |
| --- | --- |
| `config` | PAD emits padding, checks trailing bits and requires canonical padding. The padding symbol is ASCII 61. This checks the constants, not their use. |
| `size`, `byteSize`, `overflow` | For every usize argument, the padded length is four times the rounded-up count of triples, or None if that would overflow. This is the UTF-8 length from `V2.Base64.encode`. |
| `padding`, `oneByte` | Given the correct count of unpadded bytes and a slice of exactly the expected remaining size, add_padding writes only `=` and returns the exact padding count. |

Aeneas drops two Step fields, forward_overflowing and backward_overflowing. [Diagnostics](diagnostics.py) checks that add_padding calls Range.next and not those fields. The generated loop must use StepUsize. The proof uses Aeneas's usize iterator and slice update specifications.

[The probe](verify-base64.rs) compares [Lean cases](Base64Vectors.lean) with STANDARD in both directions: empty input, every one- and two-byte input, repeating ascending bytes for lengths 3 through 258 and nine malformed strings. These do not prove the wrappers, alphabet lookup, decoder, UTF-8 construction, allocation or callers. Charon and Aeneas reach unsupported pointer metadata in the Engine wrappers and unsupported outer-loop breaks in decode_complete_quads and decode_suffix when starting from decode_helper.

In a disposable copy change only the addition for the final group, suppress overflow or write `>` instead of `=`. For proof mutations use the copied base64-src directory in the check output. Re-run just the extraction, translation and audit there. For probe mutations rebuild the copied library with rustc, using the edition, crate and feature arguments after `--` in the B64 extraction. Recompile verify-base64.rs with `--extern base64=libbase64.rlib` in place of both Cargo paths and run it against the original base64.txt. Do not edit Cargo’s registry. Require the size or padding proof to fail. Separately disable required padding or allow trailing bits and check both the config proof and probe. An alphabet swap to URL-safe characters should break the probe even when the helper proofs pass. Restore and rerun.

### JSON and viewport reports

A transposed viewport can resize a different axis on the shared PTY. Compare [the payload rules](../../../spec/V2/Payload.lean), [message.rs](../../../crates/proto/src/message.rs), Fields/Types.lean and Fields/Funs.lean. The two extracted `From` implementations have no external calls. Both pass Profile through unchanged. [Fields/TypesExternal.lean](Fields/TypesExternal.lean) reuses the Profile type from Model. `Payload.viewport` copies the size and profile into the server type for [Sizing.report](Size.lean). [Payload.lean](Payload.lean) checks the fields after Serde constructs a ViewportWire and before it serializes one. Check that Viewport still names that intermediate type and that [Connection::viewport](../../../crates/server/src/connection.rs) still uses `decode_object` before `check_size`. Check the [native frame reader](../../../crates/client/src/connection.rs) separately.

| Claims | Boundary |
| --- | --- |
| `V2.Json.signedId`, `unsignedId`, `lastMember`, `collapsedMember`, `V2.Payload.cursorAfter` | Integer domains, last-member lookup after duplicate collapse, and the surviving list cursor. The input is an ordered JSON value, not untrusted bytes. |
| `V2.Json.stringCost`, `appendText`, `charBounds`, `textBounds` | Byte costs in [compact JSON](../../../spec/V2/Json.lean). A string adds two quotes to the escaped content. Each scalar costs at least its UTF-8 length and at most six bytes. |
| `V2.Payload.closed`, `required`, `extension`, `sentAccepted` | Reject unknown client fields, require declared mandatory fields, ignore an extra server field and accept sender-shaped values under the same shape's receiver rule. No raw parsing or duplicate collapse in this implication. |
| `V2.Payload.profileShape`, `viewportShape` | A report with u16 dimensions and optional u32 cell sizes produces the sender shape, with a profile only if supplied. Shape precedes nonzero size and colour semantics. |
| `Payload.profileProjection`, `profileJson` | For every typed Rust profile, projecting through the size model produces the same JSON as reading fg, bg, cursor and scheme directly. Swap fg and cursor in `Sizing.profile`: this proof must fail even when the two conversions still round-trip. |
| `Payload.read`, `write`, `sends`, `roundTrip`, `witness` | Both Rust conversions succeed for all typed inputs, agree with the projected fields in both directions and are inverses. The flattened report satisfies the sender shape. No claim about serialization, decoding or the server's action. |
| `Payload.defaultSize` | The Rust SizeInfo default agrees with a new size state for every initial dimension: latest, no owner. Follow [size_default](entry.rs) to the generated defaults for SizeInfo, SizePolicy and Option in Model. The codec probe separately checks Session when size is missing. |
| `Payload.check`, `checkCases` | For every typed ViewportWire, the server size check on the converted report agrees with `V2.Size.valid` on the original columns and rows. The witnesses accept 81×24 and reject 0×24. This does not prove Serde or the connection dispatch. |

Run `cargo xtask protocol --check` too. [Payload examples](../../../spec/PayloadExport.lean) compare the allowed shape with direct decoding of VIEWPORT, reading RESIZED and parsing list params after conversion to a JSON value. A repeated known key in VIEWPORT fails. A repeated list cursor can reach the parser as just the last value. A null profile fails, but a null cell width decodes as absent. A receiver also accepts `{"dark":null}` for a dark scheme, and the native client accepts a positional array in place of a RESIZED object. None of these tolerances changes the sender rules. Keep the [strict server tests](../../../crates/server/tests/strict.rs).

[Chars.lean](Chars.lean) emits the length and escaped bytes for every Unicode scalar in order. [The Rust probe](verify-wire.rs) compares the lengths with `proto::json_char_len` and the bytes with Serde's compact writer. This exhaustive scalar comparison does not prove the codec, its use on a particular field or the size of a whole response. To reproduce the extraction limits, reuse the Fields block in a disposable copy of [check.sh](check.sh), changing the two roots to just `--start-from crate::frame::json_char_len`. Aeneas reports “Unsupported switch scrutinee” on the char match even with built or optimized MIR. For `crate::message::decode_object` and `crate::frame::encode_json_frame` it reports unsupported mutually recursive traits. `crate::catalog::_::parse` reaches unimplemented deserialization. These need translator support before the checks can cover the full functions.

Try the 81×24 witness with 9×19 pixel cells. In message.rs set rows from cols when decoding, or height from width when encoding. Expect 81×81 or 9×9 respectively and failure of `read` or `write`. Swapping cols and rows both ways preserves the round trip but breaks both projections. Remove the optional-object decoder on the wire profile: the Rust example must catch `profile: []` becoming an empty profile. In [frame.rs](../../../crates/proto/src/frame.rs) charge one byte for every unescaped scalar: the probe must fail on U+0080.

### Encoder arguments

Does each wrapper pass the correct type, channel and byte slices to the common writer? Compare [the wrappers](../../../crates/proto/src/frame.rs) with [the forwarding proofs](Forwarding.lean). Check the ordinary payload as one slice. For OUTPUT, check three slices: [the offset bytes](../../../spec/V2/Output.lean), first and second. Keep the split even when a slice is empty. `proto.plainArguments` and `proto.outputArguments` compare the exact arguments. In `proto.plainCall` and `proto.outputCall` the same arguments must work for **every** pure callback. A callback can distinguish any two lists of slices. The projection uses [the frame kind](Wire/Tags.lean) and `writeOffset`.

Aeneas cannot translate the nested borrows in `encode_parts`. Extract both wrappers with that callee opaque. [The adapter](forward.py) checks the generated preambles, the full shared frame type against Wire/Types.lean, the wrapper blocks and the external signature. Inspect Forward.lean in the scratch directory. It includes both generated definitions byte for byte under a local binding of `frame.encode_parts` to a parameter. It does not import the external template. A change to the preamble requires checking the imports, namespace and name resolution before updating the digest.

These equalities concern results, not a trace of calls, pointer identity, side effects or caller policy. They do not prove the writer computes the right length, allocates a buffer, emits a frame or delivers bytes. [The replay proof](Frames.lean) records descriptors at the server boundary.

### Frame assembly with owned parts

Does the writer append every byte in order and encode the total payload length? [The proof](Writer.lean) covers a **representation adapter**, not the original borrow structure. The direct Aeneas translation of `encode_parts` fails on nested borrows in its loop. To reproduce that limitation, run the Packet translation command on Borrowed.llbc in a separate scratch directory. If it succeeds, check whether a direct proof can replace this one.

[The adapter](parts.py) copies the protocol sources into scratch and appends a public twin of [the private writer](../../../crates/proto/src/frame.rs). Only its name, visibility and argument type change: `&[&[u8]]` becomes `&[Vec<u8>]`. Compare both bodies byte for byte. [Check the LLBC](diagnostics.py) for both iterator receivers, both wrappers' dispatch and the calls in both bodies. The closure changes from slice length to vector length. The final append gains a vector dereference. Those checks do not prove observational equivalence for the borrowed Rust function.

Inspect Packet/Funs.lean. The actual translated map closure computes each length. [The shared sum contract](Library.lean) starts at zero, asks the translated iterator for each element and uses checked usize addition. It does not model a particular standard library fold optimization. The header call uses the [direct translation](Protocol.lean), not a second header model. The final loop uses the supplied iterator, vector dereference, byte clone and vector extension.

- `Writer.sumParts` and `Writer.appendParts` work from an arbitrary iterator position and running total or output prefix. `Writer.emit` proves the exact header and concatenated bytes when the payload fits u32. Above u32, `Writer.tooLong` proves the translated result is `fail .panic`. In the current translation, `expect` receives a failed conversion.
- Require ten plus the full payload length to fit usize. Assume allocation and reservation succeed, including the reservation **before** the u32 check. Aeneas models `Vec::with_capacity` as an empty vector. The proof does not observe the reservation or cover capacity limits, allocator failure, usize overflow or a release build's wrapping arithmetic.
- `Writer.emitProjected` uses vectors with exactly the supplied slices' contents. `Writer.plain` and `Writer.output` instantiate the wrapper proofs with that callback. `Writer.roundTrip` recovers the OUTPUT channel, offset and data with the V2 parsers if the frame limit permits the payload. This is not a direct proof of the server writer, aliasing, pointer identity or delivery.

In scratch, add one to each part length or flip one channel bit in the original writer. Recreate the twin and require the length or header proof to fail. Run [the Rust probe](verify-wire.rs) independently for each mutation. The failed proof stops the runner before that check. Use chars.bin from a successful run. Test the conversion at u32 max and one above with scalar arithmetic only. Do not allocate a frame at that size.

### JSON discovery

[The model](../../../spec/V2/Discovery.lean) assigns a shape to each method's params and result, each event variant and each JSON frame. Client objects with fixed fields are closed. Result objects admit new fields. [Shape](../../../spec/V2/Payload.lean) checks presence, absence, known enum values, integer widths, arrays, maps, alternatives, local constraints and standard padded data. Some checks, such as base64, apply after parsing. The receiver mode includes selected tolerances, not every Serde input. It does not predict full request acceptance. For example, the subscribe schema allows `after` without `incarnation`; dispatch does not.

| Claim | Result |
| --- | --- |
| `frameAgreement`, `uniqueErrors` | Exactly JSON frame kinds have a shape. Each method lists distinct error codes. |
| `numbered`, `eventTag`, `exitVariant` | Events require a sequence header and a variant whose tag matches. A sender supplies exactly one of code and signal in Exit. |
| `sendSelection`, `sendData`, `followData`, `resizeChanges` | Send has one payload and cannot paste keys. Encoded data passes the send shape; accepted Progress data is canonical. Resize needs at least one of cols, rows or policy. |
| `describeExact`, `describeSubset`, `unknownMethod` | A method's definition names are precisely those in its nested argument and result shapes. Every such definition is in the full catalog. Unknown names have no description. |
| `helloShape`, `helloReceived`, `welcomeShape`, `established` | The [control projections](../../../spec/V2/ControlJson.lean) preserve a typed hello through the receiver and [handshake](../../../spec/V2/Connection.lean). The welcome fits its field domains when each limit fits u64. This is not a bound on frame length. |
| `requestShape`, `requestAdmission`, `survivingSession` | The model recovers a signed 64-bit ID and method, and checks access using the last session field from params. This step precedes typed method parsing. |
| `errorShape`, `errorId`, `noErrorId` | [Error frames](../../../spec/V2/ErrorJson.lean) carry an optional signed 64-bit ID. The receiver treats a null ID like an absent ID. |
| `pageShape`, `subscribedShape` | [Pages](../../../spec/V2/PageJson.lean) check every supplied session. A fresh subscription with bounded sequence numbers requires a valid list result. |
| `resolves`, [Discovery.lookup](Discovery.lean) | A local reference identifies its target. Given agreement on the `$ref` string observation, translated ref_name returns successfully and matches a target exactly for `#/$defs/` followed by that name. The observed string and target must fit u32 UTF-8 length. |

[Ref](Ref/FunsExternal.lean) uses the [access model's value observations](Gate/FunsExternal.lean). It supplies index dispatch and a generic byte prefix comparison. Check Ref/Funs.lean for the key, both branches and the exact prefix. Optimized MIR translates ref_name. It uses the Option::branch body already translated for Wire. Replacing its root with `crate::catalog::refs` or `crate::catalog::wire_constraints` encounters a mixed mutually recursive group. Catalog::method reaches a higher-ranked lifetime constraint in slice find. The check does not prove recursive traversal, catalog generation or actual errors emitted by dispatch.

Run `spec/check.sh` and `cargo xtask protocol --check`. [The export](../../../spec/DiscoveryExport.lean) renders the shapes as schema constraints. [The comparison](../../../xtask/src/discovery.rs) checks the live catalog's shared schemas, event bodies, frame references, method arguments, results, errors and each describe subset. It skips documentation strings. The model can be stricter than discovery: e.g. data is advertised as a string, and 64-bit integers carry a format but no explicit maximum. Each branch of the advertised Exit union allows additional fields. A sender still cannot supply both variants.

[The Rust probe](verify-wire.rs) checks Display, serialization and deserialization for each ClosedReason against independent spellings. In a disposable copy swap the Serde names of Closed and Stopping. The wire spellings still round trip but the typed check must fail. This tests the [closed_text](Publications/FunsExternal.lean) assumption in [Publication.closing](PublicationSources.lean), not the formatter implementation.

The probe frames every catalog method example and description. It checks the selected Call variant and reserialized arguments, not each typed field. It also compares these typed members with their original keys: create label, directory and dimensions, resize dimensions, follow timeout and byte limit, signal and label targets and values, send text and data, wait flags, output patterns and cursor coordinates. It checks the defaults for interactive and paste and includes the named-key and paste vectors for send. Every event kind must have an example. For session_changed and session_exited the probe supplies a session vector if needed. It matches the decoded Event variant against the tag and checks the title and body of notifications before serializing Numbered. The handshake cases compare exact bytes, with a distinct value for every limit. HELLO passes through Value before typed parsing, so the last version and client name win. REQUEST instead uses direct object decoding. For request and reply envelopes compare parsed objects, since the parser can reorder nested keys. The probe also checks that a null ERROR ID decodes as absent, contrasts missing defaulted fields with explicit nulls, and checks the selected code or signal when Exit has both keys. [The Lean probe](DiscoveryExamples.lean) checks those envelopes and contents, method and ID pairing, event tags and exact compact byte counts. It accepts integer examples only. These are catalog and vector examples, not live server executions or proofs of Serde and the framing callers.

In scratch copies swap the Serde names of ResizeParams cols and rows, or SendParams text and data, preserving schema labels. The selected Call should still round trip, but the named checks should fail. Remove a required field, relax the minimum on resize, admit an unknown status state or misroute one method error. Change only the subset collected by describe. Each must fail comparison. Substitute `#/$def/` in ref_name alone and check the translation proof separately. A malformed event tag or an invalid base64 ending should fail the Lean probe. Restore and rerun.

### Session senders

[SessionSender](SessionSender.lean) checks the widths of each field projected from the generated Session. On successful inspect and label calls, compare the returned view with the [sender shape](../../../spec/V2/SessionShape.lean). LIST and a fresh subscription use the selected page, including the actual cut for the subscription. These claims use supplied observations and item lengths. They do not require a receiver to reject all other inputs.

[The Rust probe](verify-wire.rs) builds six typed Session replies that match the [vectors](../../../crates/proto/vectors/messages.json) and two synthetic codec cases. The last two test field boundaries, not reachable states. For the running command, check that `end` and `exit` are absent, not null. The attention object must also omit `app`. Construct the Rust values directly: a Serde round trip can hide a swapped field or variant name. [The Lean check](DiscoveryExamples.lean) builds those sessions independently and compares the complete compact reply bodies, not just parsed values or lengths. The second catalog row carries the eight bodies as strings so a trailing carriage return survives. Swap label for ID in the model: the shape still fits, but the bytes must differ. Try emitting null for a missing exit or dropping size. These finite comparisons do not prove Serde correct for arbitrary inputs.

### Incremental decoding

Stream reads can stop partway through a frame or contain several frames. Compare `FrameDecoder` in [frame.rs](../../../crates/proto/src/frame.rs) with the read loops in the [client](../../../crates/client/src/connection.rs) and [server](../../../crates/server/src/connection.rs). Unlike `parse_frame`, the decoder must leave trailing bytes for the next call. Inspect the generated `push`, `next_frame` and `compact` in Wire/Funs.lean.

Start with any position P within the buffer, including its end. `Buffered` identifies the unread suffix. Require the following sums to fit usize: physical buffer length plus incoming bytes on push, P+10 on a poll and P+10+declared length for a valid header, even if its payload has not arrived. These are per-call conditions. A later call can have a different frame limit.

| Audited claim | What it checks |
| --- | --- |
| `pushBytes` | Append the new bytes to both the physical buffer and the unread suffix without moving the cursor. |
| `needHeader` | With fewer than ten unread bytes, return no frame and keep exactly those bytes at position zero. |
| `headerError` | A full invalid header gives the exact error immediately, leaving the decoder unchanged. The caller must close. |
| `nextBody` | On a valid header, keep the entire unread suffix at position zero if the payload is short. Otherwise return exactly one frame and advance past it without changing the buffer. |
| `splitFrame` | Poll with any proper prefix of a valid frame. Push the rest and arbitrary trailing bytes into the returned decoder. A second poll at the same limit gives the frame and leaves the trailing bytes. |
| `decoderExample` | Consume an empty CLOSE, wait partway through INPUT, push the rest, return AB and leave the first byte of the next header. |

For `splitFrame`, require P plus the full frame size to fit usize and, separately, the frame size plus trailing bytes to fit. This proves one arbitrary cut.

[Decode.lean](Decode.lean) composes the extracted calls against [Decoder.lean](../../../spec/V2/Decoder.lean). `Decode.pollStep` checks the projected observation, physical position and unread suffix. `Decode.trace` handles any finite sequence from a related buffer. `Decode.fromDefault` starts at the translated default, with [Vec::default](Library.lean) modeled by an empty vector. Check the position, not only the unread suffix: a pending poll compacts to position zero and a successful one advances past the header and payload. `Decode.Fits` counts consumed bytes until compaction. After a header error both drivers stop. This is a caller rule, not proof of socket shutdown, allocation, EOF or read scheduling.

Check `Decode.splitOutput`: poll with the header and offset only. The next push completes OUTPUT with byte ff, then adds an unknown 0x98 header. Expect pending, the exact payload from `encode_output` and an error. The bad header stays unread and the driver skips the final push. The witness also checks `parse_output` on the encoded payload, not the native client's dispatch.

In a scratch copy initialize the decoder position to one instead of zero and require `Decode.initial` to fail. Reverse the two slices passed to concat in `encode_output` and require `encodeOutputV2` to fail. Restore and rerun. Keep running the Rust fragmentation property with `CLANKERMUX_FUZZ_CASES=4096 cargo test --locked -p proto`.

The [drain model](Wire/FunsExternal.lean) accepts only an unbounded start and an excluded end within the buffer. It evaluates the supplied range callbacks. It assumes that dropping the unused drain removes the whole prefix. Recheck the [representation](Wire/TypesExternal.lean) if Rust starts using the returned iterator.

### Native snapshot boundaries

[The server](../../../crates/server/src/attach.rs) splits a snapshot at READY. [The native client](../../../crates/client/src/attachment.rs) feeds it to a [decoder](../../../crates/ghostty-vt/src/snapshot.rs) that cannot retry a short read. Check which bytes have to arrive before each step. The bytes needed to decide and the bytes consumed can differ.

[The extraction](snapshot.py) copies the constants and four Rust functions verbatim, without linking Ghostty. Compare snapshot.rs with native.rs in the check directory and inspect all three loops in Plain/Funs.lean. Check that [lib.rs](../../../crates/ghostty-vt/src/lib.rs) still declares the module in the [2024 edition](../../../Cargo.toml). The digest covers everything outside the two ranges, including tests. If it changes, inspect the excluded diff, imports, attributes and call sites before updating it. Never patch the extracted Rust.

For buffer B and position P, a complete header needs ten bytes at P. The first two give the tag and the next four give length L, both little-endian. Ignore four checksum bytes. A complete record also needs L bytes of payload. Its end is E = P + 10 + L. The claims hold on arbitrary bytes, not only valid snapshots.

| Claim | Result |
| --- | --- |
| `headerLen`, `envelopeLen` | Record headers and the initial envelope each occupy ten bytes. |
| `scannerRoom` | Sufficient bounds: max(buffer length, P, 10) + 10 and buffer length + u32::MAX fit usize. The proofs also work with the second bound replaced by E fitting at every full header in B, including unaligned ones. |
| `recordShort`, `recordFull` | `record_at` returns the tag and E exactly for a complete record, otherwise None. |
| `readyFrontier` | From byte ten, skip complete records up to and including the first READY (5). Return its end. |
| `stepFrontier` | From P, scan to the first complete FINISH (6), image payload (9) or PAGE (3). Return its end for 6 or 9. For 3 continue with the rule below. |
| `lookFrontier` | After PAGE, skip complete unknown records (0 or above 10). Include placements (10) through the end. For tags 1–9 require only a complete header and return its **start**, which may be P itself. |

Each scan returns None at the first missing required byte. Continuing consumes at least ten bytes. The [library model](Plain/FunsExternal.lean) assumes the widths of u16 and u32. [Shared contracts](Library.lean) handle inclusive range membership using the supplied comparisons and propagate Option failure. This does not prove snapshot validity, checksum or version checks, FFI behavior, page application, compaction, capture consistency, rendering or browser behavior. Run `ZIG=$(mise which zig) cargo test --locked -p ghostty-vt` for real snapshots, including Kitty image history in chunks of 1, 7 and 4,096 bytes.

### Snapshot capture

A retry can see a different screen. [The model](../../../spec/V2/SnapshotCapture.lean) ties a successful cut to its last observation, not the first attempt. In `retryExample` a terminal grows one column and exits between attempts. An encode can succeed at the deadline. Only a tracking-limit error before five seconds calls for another attempt.

- Review [the adapter](SnapshotCapture.py) against [session.rs](../../../crates/server/src/session.rs), [bootstrap](../../../crates/server/src/attach.rs), [terminal setup](../../../crates/server/src/registry.rs) and [the error type](../../../crates/ghostty-vt/src/error.rs) before changing a digest. [The scanner adapter](snapshot.py) also guards the Rust [encoder](../../../crates/ghostty-vt/src/snapshot.rs). [SnapshotCapture.limits](SnapshotCapture.lean) checks the two byte limits passed to the terminal, not whether the setters or tracking succeed.
- Supply the result of `check`, output buffer, capacity, ordered nanosecond readings and exact deadline. `onFailure` follows the translated InvalidValue → LimitExceeded conversion and checks one failure: reject or allow a later run for that ID. `noLive` covers loss of the live session. The model does not establish when the engine returns either error, that a wait ends, or how cancellation races a wake.
- `requested` uses [the translated cache](RecentProof.lean), including the Rust callback on a hit and after insertion. Require a bounded queue, no newer revision for this ID, and matching entries that encode the screen at its current dimensions. A hit reuses bytes but reads current metadata. A miss takes a new observation of the cache at insertion. Other sessions may insert or evict between locks. Use `otherSession` and `discard` to preserve freshness across those operations. Both paths need a reachable stream and the [session view](PagesObservation.lean) at capture.
- `invalidate` checks the revision update on output, resize, profile and end, then a cache miss. Allow room for the increment. These are the updates on paths that reach them, not proof that every change reaches one. Require stable session identity and snapshot content between increments. The initial cache is empty. Assume successful allocation, value-preserving Arc operations and faithful lock observations.
- A park read checks that the session is still parked, not that the generation is unchanged. `parkImage` needs matching file contents and metadata. File I/O, the terminal engine and its encoding relation remain external.
- [The handoff](SnapshotCaptureTransfer.lean) uses the captured bytes and cursor, not the previous task cursor. It checks the [READY scan](#snapshot-transfer), Internal on a missing boundary and the advertisement and payload of a complete transfer. It installs the captured cursor in the transfer model. It does not verify the assignment in `send_attached`, enqueue, delivery or live progress.

In disposable copies, change the retry comparison to include equality, use milliseconds for the window, remove the InvalidValue conversion or ignore the hit. Also try a stale revision, a skipped increment, a zero cursor and an inverted parked recheck. Require a source guard to reject each edit. Mutate the projected Rust separately and require fresh translation to break the relevant proof.

### Snapshot transfer

If the first READY ends at byte 20 of a 30-byte image, a nine-byte payload cap gives 9, 9 and 2 bytes, then READY. In `Example.history`, a translated pull now sends the eight bytes from f to m and the remaining markers. Only the bytes reduce the budget, leaving 65,528. The remaining snapshot history takes 9 bytes and 1 byte, then END. [The example](SnapshotTransferProof.lean) uses synthetic records to isolate splitting, not a valid terminal image or a realistic JSON frame limit.

[The rule](../../../spec/V2/SnapshotTransfer.lean) covers one snapshot attempt. Check these claims in [the proof](SnapshotTransferProof.lean):

| Claim | Result |
| --- | --- |
| `scan`, `ready`, `boundary`, `wireBytes` | The [native scanner](#native-snapshot-boundaries) gives the end of the first complete READY, or bootstrap reports Internal. In `Example.truncated`, a lone first tag byte after the header is not a complete record. Mapping the observed bytes back to wire octets loses nothing. |
| `advertise`, `start` | The ATTACHED call preserves the supplied cursor and session and announces the exact image length. The initial chunks cover precisely the prefix through READY. The task retains that position, zero live bytes and the gap flag. |
| `chunk`, `inactive`, `progress` | Each pending turn sends the next slice capped by both the frame limit and 65,536, resets live credit and clears the snapshot and emits END only at exhaustion. If READY consumed all the bytes the next slice is empty. No pending snapshot means no send. There exists a finite sequence of calls to completion. |
| `Served.follows`, `complete` | Every such completed trace, including intervening live batches, projects to the same bytes in order with exactly one READY and one END. `Complete.interrupt` covers any frame prefix without END: no stream before READY, and after READY an in-flight transfer at a matching position. |
| `priority`, `charge`, `chargedPriority`, `delay` | A live output count of at least 65,536 forces a history turn before the next pull. Only output advances the burst clock. A nonempty burst under budget can wait until 1 ms after the previous output, unless a marker is pending or the observed input offset lies in [cursor, end). No latency guarantee. |

Compare [the slices](SnapshotTransfer.py) with [bootstrap, serve, pull and send_snapshot_chunk](../../../crates/server/src/attach.rs) and inspect transfer.rs. The initial loop omits the high-water wait, so use only a prefix if interrupted. The observer records typed arguments before encoding, using a mutable writer. It renames `done` to avoid a generated name collision, leaves `note_finished` opaque and imports the actual scanner from Plain. It assumes [immutable Arc dereference](Gate/FunsExternal.lean), [Option writeback](Library.lean), [ordered slice iteration and nanosecond clock arithmetic](SnapshotTransfer/FunsExternal.lean). The slice uses std’s Instant for Tokio’s wrapped Instant. Require scanner room, positive frame size, representable time addition, image length plus the capped chunk fitting usize, and space for the existing observer prefix plus image length plus three frames.

The task starts at the supplied cut. For an eligible live turn at a genuine cursor, `liveBatch` joins [the stream proof](#exact-replay-from-a-genuine-cursor) to the transfer at the same channel, frame limit and cursor. The actual remaining budget plus output payload length equals 65,536. This supplies a live step of `Served`; that relation also allows externally supplied batches with matching credit. Neither the choice of turn nor control precedence, capture, ATTACHED serialization, queue behavior, cancellation, delivery or display follows.

To challenge the split in a disposable checkout, change `sent: ready` to `sent: ready - 1` in bootstrap. The first history frame would repeat byte 19 in the example. Expect the earlier [context guard](turn.py) to reject the edit. To isolate the proof, run a disposable copy of [check.sh](check.sh) with the original Rust sources. Insert the mutation of `$out/attach.rs` immediately before `mkdir SnapshotTransfer` in that copy. This gives [the slice](SnapshotTransfer.py) the changed bootstrap in a fresh output directory without changing the earlier extractions. Require `start` to fail. Restore the clean sources and rerun the full check. Rebootstrap starts a new attempt, not a requirement to finish the old one.

### Assumptions

The protocol promises at least the configured byte tail. The proof checks the stronger rule used by Stream and the Rust oracle. Each operation is one exclusive call. Success means the extracted model returns `ok` with checked arithmetic. This excludes failures and wrapping release executions. Extraction uses Charon 0.1.322, [Aeneas 2e3d448](https://github.com/AeneasVerif/aeneas/releases/tag/nightly-2026.11.23-2e3d448) and Lean 4.36.0. It uses Rust nightly-2026-09-17 with rustc-dev and ignores the workspace minimum Rust version only for this build.

Trust the translation and review the handwritten [deque type](Model/TypesExternal.lean) and [operations](Model/FunsExternal.lean). Lists model successful queue operations, prefix drain and slice extension, not allocation. For `as_slices` we trust that the two pieces concatenate in order. The model uses a prefix and remainder. Writers preserve a placeholder split, not the physical layout. Check that no writer has started inspecting the split. The read theorem varies it independently after every history, so it also covers layouts those writers never produce.

The deque model checks that the predicate succeeds and gives a prefix of true results followed by false results. It rejects a false followed by a true instead of guessing how Rust searches unordered data. Rust can probe in any order, so require `seqPredicate` for the actual closure passed to `partition_point`. For `range(start..)` the model checks the index and represents the iterator by its ordered suffix. It trusts the library contracts, not a particular search algorithm or iterator layout.

For the finite deque iterator, `next` yields the head and tail. A peek, including the coalescing peek before the loop, preserves the logical suffix. On a false predicate `next_if` keeps that suffix too. This assumes a stable deque, not an arbitrary iterator with side effects. Aeneas filters trait fields absent from its iterator model. Check that the generated code still calls the modeled peekable operations with the concrete deque iterator, and that the [external definitions](Model/FunsExternal.lean) evaluate the supplied closures.

Log uses a separate Rust crate name (`logcheck`) and scopes its file and formatting models to that crate. [Its type imports](Log/TypesExternal.lean) also load Gate and Model before Lean assigns names to generated discriminant instances. Keep the joint import check: isolated proofs alone miss collisions.

Inspect the [derived copies](../../../crates/proto/src/message.rs) in both Model/Funs.lean and Log/Funs.lean. Check that `Task.pull_loop.body` and the closure in `progress` call the translated `Exit` clone. Only [the frame observer](entry.rs) also clones `Exited`; this is not serialization. [Library.lean](Library.lean) assumes a successful string copy preserves the signal text. Allocation failure is outside the model. The translated clones use Aeneas’s bind, so the `exitCopies` audit now includes Classical.choice.

The extracted `index` uses Aeneas’s checked u64-to-usize conversion. Its `expect` ignores the error formatter, modeled with the unit formatter. The proof establishes that in-range reads need no error path. Check that `Stream.read` still uses the extracted option branch and passes both pieces to concatenation. The model borrows the supplied slices and joins their bytes in order if the length fits usize. It trusts deque lookup by logical index, copying a byte unchanged and propagating an absent value as `None`. These contracts cover the calls here, not arbitrary clone implementations.

Apply the write bounds at every step. The proofs don't establish that callers enforce them or that memory is available. Page context alone doesn't check the tail filter. For a real reconnect use [attach-resume](../verify-clankermux/features/attachments.md).

## Challenge the claims

Passing a projected record unchanged does not prove that its fields match the source. At each conversion, check the original named fields with asymmetric values (81×24, 9×19 cells, distinct profile colors). Change only the projection: swapping the axes in `ResizeControl.pushed` or the colors in `Sizing.profile` must break the corresponding proof.

Challenge the model separately. In `as_slices`, replace both uses of `q.splitAt` with `(min q.splitAt 1)`. The pieces still join correctly and the two-byte example still works, but `ringSplit` must fail: a three-byte ring can no longer split after its second byte. Restore the model.

In a disposable checkout change one thing at a time in stream.rs, limits.rs or attach.rs. Re-extract with the check above. Confirm the corresponding failure against Rust, then restore and rerun both checks.

- With one byte of space append `AB`. Keep the prefix instead of the suffix: the cursors still look right, but reading at 1 gives `A` instead of `B`. Separately, ignore the discarded byte when advancing the start, return zero from `retained_start`, or omit the start from `offset`. The expected start is 1 and offset is 2.
- Return early from append at zero capacity. One byte must still advance both cursors to 1. Also try advancing the start on a resize: with no output, both cursors must stay at zero.
- With capacity eight append `abcdefgh` then `ijklm`. Run `ZIG=$(mise which zig) cargo test --locked -p server --lib stream::` for the [wrapped frame test](../../../crates/server/src/stream.rs) and history checks. Try rejecting the earliest retained start or swapping the slices: reading 5 to 13 must give `fghijklm`. Returning an empty pair at 14 is wrong: the cursor is invalid. Omitting the second piece loses `i` from 6 to 9. Ignoring the end of [6, 8) returns `ghijklm` instead of `gh`. For a reversed end, check directly that 6 to 5 returns an empty pair, not `None`.
- With the same wrap, swap only the array passed to concat. The owned read from 5 to 10 gives `ijfgh` instead of `fghij`. Separately clamp the start to the retained range: a read from 4 must give `None`, not `fghij`.
- With room for two bytes append A, then CR LF. Look up the next index instead: the predecessor at 2 becomes LF instead of CR. Replace checked subtraction with saturating subtraction: position 1 gives CR instead of `None`.
- Make three separate copies panic on valid calls: create with limits (0,7), append four bytes at byte capacity three, or add a first resize with limits (3,0). Check `constructSuccess`, `appendSuccess` and `markerSuccess` respectively. A proof about the state after a successful call alone would not rule out that panic.
- Start latest_seq at 1: even the empty history has the wrong count. Advance by 2 instead of 1: two resizes with space for both leave 2 and 4, not consecutive numbers.
- Pop twice on marker overflow. With both limits one, two resizes at offset zero must leave the second marker and accept cursor 1. An empty queue would still be consecutive. Also try skipping eviction at limit zero and evicting when the count equals the limit. One resize exposes either error.
- Replace the supplied marker kind with a fixed 80×24 resize. The Rust history oracle must reject the first retained 80×24 resize when it expects 81×24.
- Change the append eviction comparison to `<=`. With both limits one, resize then append one byte. The resize at offset zero disappears. The suffix alone can still be valid.
- Change the front marker test to `< after + 1`. One retained resize should satisfy cursor zero, but the predicate rejects it.

With byte limit 3 and marker limit 2, append one byte, resize to 80 columns, append one byte, then resize to 90 and 100. Expect sequences 2 and 3 at offset 2. Check these failures independently:

- Stamp sequence 3 at zero. The offsets become [2, 0]. Check them directly, not the result of a partition search on unordered input. The insertion proof can fail first.
- Use a strict comparison in `seq_at`: position 2 gives 1 instead of 3. Return only the retained count through the position: position 0 gives 0 instead of 1.
- Skip the first successor in `markers_after`: cursor 2 misses the 100-column resize. Limit the input to `proto::cap` to one inside limits.rs: cursor 1 loses the 90-column resize. Keep the original modification time and check that the generated body in Funs.lean still changes.
- Treat a future cursor as zero. Query u64::MAX directly: it must yield nothing. The bounded Rust oracle only queries up to the latest sequence.

To challenge replay, use byte limit 8 and marker limit 2. Append `abcde`, resize to 80 then 90 columns, append `fgh`, resize to 100, then append `ijklm`. Cursor (5,1) must get `fghijklm` and resizes 2 and 3. Cursor (5,0) must fail the marker check. Return the retained count from `latest_seq()` instead of the total: it gives 2 instead of 3. After restoring the getter, append `n`. Byte eviction and marker capacity now overlap: two markers are gone, not three. Cursor (6,2) must get `ghijklmn` and resize 3.

Challenge the log readers in a disposable checkout. After each mutation, check the real response and rerun [check.sh](check.sh) through `audit Record`, then restore the source. The Log block needs the generated Gate types and StreamProof.

- In [follow](../../../crates/server/src/registry/runner.rs), change the conjunction of `closed` and `result.is_none()` to a disjunction. Poll a running command without a timeout. It now gives Internal instead of progress. Expect `Follow.checked` to fail.
- In [completed](../../../crates/server/src/log.rs), skip the check of `completion.incomplete`. With `abcd`, recorded offset 4, exit 7 and incomplete set, `record` from 1 with limit 2 can now return `cd` instead of Internal. Expect `Record.completed` to fail. If [read.py](read.py) also rejects a record change, first record that failure. To isolate the Log proof, rerun the same setup with the original inputs, then copy the changed server read source into the scratch directory as `server-read.rs`, rerun [log.py](log.py) there and run `mkdir Log` through `audit Record`.

Challenge the copies in a disposable checkout. Restore the original Rust between mutations and rerun on clean sources.

- Replace the derived `Clone` for `Exit` with one returning code 0 for every code. Confirm in Rust that copying 7 gives 0. Separately copy every signal as an empty string and check TERM. Re-extract each time: both `exitCopies` and `Follow.exitCopies` must fail. [check.sh](check.sh) stops on the first error. To test Log independently, run the setup through Model translation, keep the `audit()` definition, and run `mkdir Gate` through `translate Gate` before `mkdir Log` through `audit Follow`. Do not run the Model proofs in that isolated check.
- Change only `Exited::clone` to zero the sequence. A record numbered 4 must expose the error in Rust. Only `exitRecordCopies` should fail among the three copy checks.

For a live check, start a private server with `--log-dir`. Use interactive `run` with `/bin/sh -c 'stty -echo; printf A; read answer; printf B; exit 7'`. Resume from (0,0) on the current incarnation. Once you receive A, start `follow` from 0 with a timeout while the child is still waiting. Send a line. Require AB and exit 7 on both the attachment and the pending follow. Restart the server with the same logs and repeat the follow.

For frame ordering use byte capacity 8 and marker capacity 4. Append `abcde`, resize to 80 then 90 columns, append `fghij`, resize to 100, append `klm` and exit with code 7. Start at (5,0) with five bytes of budget and an ample frame limit. Expect both resizes, output `fgh` + `ij` across the wrap, then resize 3 on the next turn despite zero budget. Stop at (10,3) with the exit still pending.

- In attach.rs swap the output slices, pass the wrong offset or channel, or advance the cursor without debiting the budget. Check the frames and the next state. Move the stop before the marker loop to lose resize 3.
- With eight bytes of budget, ignore the next marker to get `fghijklm` instead of `fghij`. With a ten-byte payload limit, ignoring the offset overhead can send more than `fg`. These small limits exercise the turn in isolation, not a working connection.
- Shadow the remaining budget with `let budget = budget - len;` instead of updating it. The next turn still has the old allowance. Require `pullOutput` to fail.
- Separately make the model’s peek consume the head. `iteratorView` must fail. Change the initial marker query outside the extracted loop: the context check must stop extraction.

In `Reconnect.openWitness`, offer a foreign maximum marker, a future marker and a future byte. On an empty live stream, (1,0) passes the marker check. Remove the upper byte bound and require `Reconnect.decisions` to fail: resume would accept a future byte. In `Reconnect.tiedGap`, keep only one marker. From (0,0) one resize at byte zero permits resume. A second at zero loses marker one. Invert the gap predicate or make a boundary strict. Require the corresponding proof and isolated Rust result to fail.

For exact replay, swap the resize dimensions or replace exit 7 with exit 0 in the production pull loop. Check the fresh descriptor, not just its tag. Expect the marker drain proof to fail. Separately, reset the returned marker cursor between the two pulls in the growing example. A repeated resize violates the next sequence check even though the finality rule still accepts the tags.

For finality, repeat the A/B witness with a fresh iterator on the third pull. Reset `self.cursor.marker` to zero in the drain: the next pull repeats the resize and exit. Expect `drainMarkers` to fail. Separately return `none` for an exit in `Finality.project`: `projectMarker` must fail. Try a late append of C to the storage layer: the next pull emits C at offset two. That breaks the source premise, not the replay theorem. Repeat after a gap: with two bytes of capacity, write ABC, detect the gap at (0,0), resize and take the live cursor (3,1). The next exit is at (3,2). A late D then appears at offset three.

For the batch, use the same history. With eight bytes of budget and a ten-byte payload limit expect both resizes at 5, then `fg`, `hi`, `j`, resize 3, `kl`, `m` and exit 7. This limit tests output chunking only: a serialized resize would not fit. At (5,1) with zero budget expect only resize 2. Compare broken batches with the proofs in a disposable copy of the Rust loop. **Bound the loop before running mutations.** Fail at the start of turn D+2, before adding any frames in that turn. With a strict marker comparison, the cursor can still be at (5,0) at the start of turn ten: the loop keeps appending empty output and never stops. Discarding the old prefix can leave just the exit frame even with a correct final cursor.

For framing, change one field at a time in frame.rs. Send nonzero flags, swap channel byte order, reject a length equal to the limit or accept a trailing byte. Pass the raw example above to `parse_frame` with limit 12: expect success. Append one byte and repeat: expect `LengthMismatch` with length 12 and payload 13. Parsing the original twelve-byte payload with a big-endian offset returns 0x0102030405060708.

In `encode_frame`, pass the payload twice. Expect `proto.plainArguments` to fail. Restore it. Swap the two data slices in `encode_output_frame` and require `proto.outputArguments` to fail. Restore the wrapper and swap the data slices only inside `encode_parts`. This leaves the forwarding equations unchanged but can stop the separate writer extraction or its dispatch checks. For each swap, run [the Rust probe](verify-wire.rs) independently against the changed crate. It must reject `00 80 ff` in place of `ff 00 80`.

Give 0x98 the extra meaning Output in `V2.decodeTag`. Require `decodeTag_iff` to fail even though every defined tag still works. Restore the model. Swap Resized and Exited in `Lookup.kind` and require `Lookup.discriminant` to fail. Restore that map and add the 0x98 alias only to the Rust lookup. Run the Rust probe independently: the lookup proof stops the script before it reaches the probe. Both must reject the alias. Drop Closed from ALL and assert that from_u8(0x99) still returns Some(Closed) in a separate Rust check: the probe alone uses that same list. Reject attachment frames on channel 2, treat ERROR as a client or non-JSON frame, or classify INPUT as empty instead of raw. Require the corresponding policy checks to fail. Restore and rerun.

For the decoder, poll after each chunk. Send an empty CLOSE, then an INPUT header declaring two bytes followed by A. Expect the CLOSE and then no frame. Push B and the start of another header. Expect AB exactly once. Complete the third frame to check the suffix. Try discarding unread bytes on compaction, keeping consumed bytes or requiring one extra byte before delivery.

With a one-byte limit, feed just the header `98 00 01 00 00 00 02 00 00 00`. Expect `UnknownType(0x98)`. Change only the first byte to 0x11 and expect `TooLong` with length 2 and limit 1. Neither call should wait for a payload.

For `SnapshotExample.firstReady`, follow a ten-byte envelope with two empty READY records. Return the first start instead of the end: expect 20, not 10. In `record_at`, replace <= with <. An empty record with tag bytes 02 01 and exactly ten bytes at position zero must yield (258, 10).

For `SnapshotExample.lookahead`, use an empty PAGE, an empty unknown record (11) and a FINISH declaring one byte. Poll from zero. With 29 bytes expect None, with 30 expect 20. Try consuming the lookahead header: 30 is wrong. Change FINISH to placements (10): at 30 bytes expect None, at 31 expect 31. Check both cases directly in Rust.

For the two wait examples, start at 100 and send `a`, ESC, `[31m`, `b`, CR. Match a alone: expect (100, 101), not (100, 106). Use the position of the next kept byte as the resume offset to break `Wait.Example.beforeEscape`. An empty match at the end gives (107, 107), not (108, 108), as in `Wait.Example.afterLast`. Change the partition comparison to strict less-than. Check the second byte at a run boundary and the first byte, where a zero count makes the subtraction fail. With only ESC and `[31m` from 100, expect (105, 105) without a lookup.

In `Wait.Example.splitColor`, split the example above after ESC and the opening bracket. Expect the same bytes and positions. Reset the scanner at the split to break it. Try setting next_kept to the end of the entire chunk. With A and CR at 50 followed by B at 52, B must map to 52, not 51. Test the prefix loops with 64 x bytes and replace the byte at index 16, 17 or 18 with CR. The first x is processed separately. Only the CR should disappear.

Feed two ESC bytes from Ground: expect Escape then Sequence. Return Sequence for the first ESC and check the classification directly. The wait text stays empty either way, but the [tail reader](../../../crates/server/src/read.rs) uses Escape to interrupt pending UTF-8. The bytes C3 1B 5B 6D A9 must not join into é.

In `Wait.Example.splitLiteral`, scan pin at raw 100, then g. Expect no match, then [100,104). Restart at zero for the next two cases. Try xxpin then g!ping: expect [2,6), not [7,11). Move the search start one byte too far, or search the whole buffer but still add the saved start. For a trim case, scan 262,142 x followed by pin in one chunk, then gping. Expect the retained start 131,069 to resolve to raw 262,142. Invert the trim branch and also test a match at the beginning of an oversized chunk.

In `Wait.Example.singleRun`, trim 262,145 copies of x starting at raw offset 100. Expect 131,072 bytes and just one run starting at (0, 131173). Feed nine more bytes without a gap. Expect a prior length of 131,072 and scanned offset 262254. Try retaining starts equal to the cut: a cut exactly on a run must not duplicate its start. For `Wait.Example.gapExample`, scan `ady!ready` from 100 after a gap. Expect new text only, with the match at [4, 9) mapping to raw offsets (104, 109). Skip the reset and try again with old text `re` followed by an unfinished OSC.

For `Journal.Example.replay` use count 3 and max_frame 4. Journal inputs of lengths 2, 2 and 4 fit exactly. Adding 3 leaves just the last two frames, with cursor (3, 4). These are sample byte vectors, not wire frames. After 2 selects replay. After 1 must signal a gap **and** suppress replay. Change `(!gap).then_some(after)` to `(!gap || same).then_some(after)` to break just that second requirement. Also try a duplicate request from another incarnation: it must fail rather than report a gap.

In a disposable checkout, rebind `first` after `state.cursor()` so a request without an `after` gets false. [The Rust replay test](../../../crates/server/tests/events.rs) must miss the first event. The digest must stop extraction. Update the disposable digest and rerun: `selection` must reject the changed flag even though the reply is unchanged. A reply through a cloned writer or a return before registration must also stop extraction.

Restore each change before the next. For a gap, page or filter mutation, check the digest rejects it first. Then update only the disposable digest to challenge the proof. Change the replay filter to `>=`: Rust replays 1 after cursor 1 instead of 2 and `replayLoop` must fail. Drop the page's `next` to break `selection` and the [page size test](../../../crates/server/tests/limits.rs). Replace `|=` with assignment in control.rs. A second cursor request on an active connection must still be rejected after the first duplicate; `dispatch` must fail.

For `Tail.Example.beforeQuote` pass 16 copies of x followed by a quote with budget 17. Expect 16 bytes and no further fast progress on the quote. Also try a quote then aa with budget 3: the slow path spends two on the quote, leaving room for only one a. Replace `budget - self.json` with `budget` to break that bound.

In `Native.Example.replay` start at (5, 0) with budget 8. Expect (13, 4) after the wrapped output and exit. With zero budget at (5, 1) still accept the tied resize and reach (5, 2). Remove the question mark on either marker call and try a duplicate: the error must propagate. In `Native.Example.overflow` the old marker is u64::MAX. Even the wrong-offset diagnostic evaluates marker + 1, so expect checked overflow, not Desync. This says nothing about release overflow behavior.

Change one extracted decision at a time. Accept a zero row, fill a missing row from columns, retain the old owner on a policy change or keep the closing viewer. Each must fail the corresponding policy proof. Queue an 8×16 cell report followed by one with only height 18. Dropping the prior width, forgetting the earlier recorded change or scheduling a second timer must fail `Sizing.coalesced`. Swap the axes only at `add_marker`: `Resize.resizeTo` must fail even if selection and the stream storage checks still pass. Return false if the PTY ioctl fails: the engine resized, so the marker must still be added.

In `Viewport.Example.reports`, 100×30 and 80×40, with missing reports interleaved, give 80×30. Without any report keep the current size under Smallest. For Latest, viewer 5 is gone while owner 4 remains. Expect the supplied 81×40 with no owner. Try keeping the old owner, or use a column instead of a row in the fold and reverse the order of the two viewports to expose the difference.

For `History.Example.selection` load records starting at 1 and 5 with output at 2 and 6, then a prompt at 9. Expect the second record including exit −1. Restrict the predicate to starts below 5 and check for the wrong record at 1. Separately reverse the order on export or load. A round trip alone can miss two compensating reversals.

Set the initial data to a nonempty literal or the formatted path. An open failure must still return empty data. In an isolated Rust harness fail metadata after open, then separately fail a read with a dirty buffer after reporting the correct length. Map the first failure to InvalidRequest or ignore the second. Require the proof and the Rust probe to reject each change.

In `Follow.Example.lastTwo`, a completed ABCD after 1 with limit 2 gives CD at (2,4) even with both flags set. Read from after instead and expect BC. With end 4 an error can leave XY in the buffer at 2: return no data and stay at 2. At 4 that same error must not affect the empty read. Check both orders of length mismatch against the recorded end in `truncated` and `pastRecorded`.

A tactic error isn't a counterexample. Use [the maintainer](../maintain-formal-verification-skill/SKILL.md) to distinguish proof drift from a bug and use a clean run as a baseline only after checking the covered source. Keep the bounded oracle's revision separate. Use [the creator](../create-formal-verification-skill/SKILL.md) for new guarantees.

### Program status

[The adapter](status.py) takes records.rs, the terminal report types and `Session::ack`. It extracts the successful edit closure and reply from control.rs and the load and removal event from `Registry::restore`. Check both cuts against the Rust. The guard pins the surrounding code. Review all of records.rs before updating its digest. In scratch, append `impl Records { pub fn reset(&mut self) { self.by_id.clear(); } }` after the test module. The adapter must stop before extracting the prefix. To challenge a proof, review the mutation first, then update only the scratch digest. Supply `p.record_ids.as_deref()` as an optional slice. Direct extraction of the borrow generates `DerefVec String` with a type argument the Lean backend makes implicit.

[The model](Status/FunsExternal.lean) represents a BTreeMap by entries in ascending key order. Review String comparison, option equality, clone, replacement and the mutable iterator: it must write each visited value back to its original key. Map iteration order and allocation are library assumptions. `announce` records the table and pending events at the call. `emit` records an event, not its delivery.

- [ProgramProof](ProgramProof.lean) checks record cloning, tick increments and mark updates against [the rules](../../../spec/V2/Program.lean). Assume keys match record IDs and saved records carry a seen flag exactly for done and error. The translated load and ack preserve those properties. Acknowledging the same IDs twice after a load returns no IDs the second time. The report tick does not advance.
- [AckProof](AckProof.lean) checks the returned IDs, changed flag, exact queued events before announcement and one restore removal batch only for nonempty dropped IDs. It assumes room for calls and events, representable counts and well-formed saved records. It starts inside a successful metadata edit. Lookup, stopping, locking, file selection and persistence remain outside the claim.
- `projection` checks named fields and the session ID and reason of both status events. `Example.restoreAck` restores a done, working and error record. Only the working ID is dropped. The first edit returns both durable IDs in key order and queues their seen changes. Repeating it returns no IDs or new events. Swap kind and app in `ProgramProof.record`; `projection` must fail. In scratch status.rs change `StatusReason::Ack` to `Restore`. Re-extract and require `sessionAck` or its event loop proof to fail. Restore and rerun.
- The restore bound requires the durable records to fit. Loading two durable IDs saved before lowering `limits.records` to one can restore both. `Records::load` does not receive the new limit.

### Reports, cleanup and attention

[ReportProof](ReportProof.lean) checks the empty table and record cap from the two initializers in `Session::blank`. Compare those expressions to `initial` in status.rs. The limits are inputs, not a claim about defaults or the rest of session creation. The report proof checks the supplied timestamp, terminal fields, new-ID test, seen reset and report tick. It does not validate RFC 3339 syntax or restrict the progress byte to 0–100. [The size rule](../../../spec/V2/Report.lean) starts with an ordered table within the cap. On overflow the report event goes first, then an eviction batch. [RemovalProof](RemovalProof.lean) checks the oldest choice, subtree cut and transient cleanup. Use the input state at each cleanup call. The prompt proof starts after marking commands and updating prompt offsets. The exit proof starts after flushing effects and writing the exit marker.

Inspect the [source cuts](status.py) against records.rs. Aeneas cannot return both an eviction and the mutated map from the captured `bool::then` closure. The adapter lifts the exact test and body into an `if` helper. It separates selection from deletion for clear, passes owned strings to comparisons and uses explicit cloning. Compare the slash separator, prefix and parent operations to Rust's string functions. Check the clock and kind conversions against valid UTF-8. These proofs assume allocation succeeds, the table size fits usize, the clock length fits u32, the tick increment fits u64 and pending events have room.

[The report clock](../../../spec/V2/Clock.lean) gives each stored record a positive, distinct tick no later than the current counter. Load establishes that invariant. Reporting, cleanup and ack preserve it. Check that the translated inspection then returns every key, even though the implementation filters out zero ticks.

[AttentionProof](AttentionProof.lean) checks the nearest app including the root. Inspection keeps positive ticks in key order and resolves app. Storage sorts by tick without inheriting app. Compare urgency, depth and newest tick with [the ranking law](../../../spec/V2/Attention.lean). Nonempty depths count slashes plus one and must fit usize. The adapter sorts cloned values and ranks owned records. The minimum model materializes candidates and chooses the first tied minimum. Keys are pure, comparisons total. No claim about arbitrary callback effects or comparison order.

[Observed](Observed.lean) feeds the translated record lookups into the translated session view, then that view without records into the announcement decision. Compare `Records` in pages.rs to the results of `resolved` and `attention` in status.rs. The two translations generate separate protocol types. Check every field and reason in the conversion. Import Held.Types and Drain.Types before Status.Types to avoid duplicate discriminant instances.

Check `ReportProof.projection` against each terminal state, kind and field. `Observed.Example.eviction` supplies a blocked permission request at a one-record limit. It reads both session views from the returned table. The announcement appends a session change to the report and eviction events. Check that `emit_all` emits those three events in that order. The full session view includes the new record. The record-free view omits it. Both show the same attention. This checks `to_proto`, not dispatch. Expect the report before the removal. Swap the title and app in `ReportProof.project` or change `.Evicted` to `.Clear` in `Observed.reason`. Expect the projection or event proof to fail. Also swap clear and eviction in both `Observed.reason` and `Publication.reason`. Their composition hides the swap, but `Observed.reasonProjection` must fail. These joins do not prove when the effects drain, how the calls interleave with other sessions or when the client receives anything.

Challenge these checks in a disposable checkout. Change the slash separator, mark a replacement as already seen, pick the newest victim or change the reason for a prompt removal. Check the failing record or event assertion in Rust. When the adapter rejects a source change first, inspect the guard and separately mutate the extracted body before checking which proof fails. In status.rs, change only the separator passed to `starts` from `"/"` to `":"`. The model decodes both separators. Re-extract and check that `RemovalProof.test` fails on the subtree predicate.

### Session pages and metadata

Compare [list and inspect](../../../PROTOCOL.md#control) with [the page model](../../../spec/V2/Pages.lean). An interactive command has a terminal; a pipe-only command does not. The server holds registry membership stable while it visits sessions, but each terminal has its own observation time. Neither a page nor a subscription freezes all session state.

| Audited claim | What it checks |
| --- | --- |
| `Pages.session`, `attachments`, `history`, `truncate` | [Session projection](PagesObservation.lean) selects live or parked fields, truncates title and path at the longest fitting UTF-8 prefix, preserves attachment order, copies attention and includes resolved records only on request. The live cursor agrees with a reachable stream history. |
| `Pages.get`, `inspect`, `label` | [Dispatch](PagesDispatch.lean) distinguishes missing terminals and returns full records for inspect. Label checks bytes before lookup, then stopping. Success changes only the label in the edit callback and attempts a change event before replying with the same record-free view. |
| `Pages.loopPage`, `pageOf`, `list`, `subscribe` | [Page selection](Pages.lean) starts strictly after the supplied key. It takes the longest prefix within the count and byte rules. With no replay parameters, [subscription](PagesDispatch.lean) uses this same first page and the journal cut, even on a repeat. |
| `V2.Pages.membership`, `ascending`, `resume`, `advance` | For ordered, distinct keys matching terminal IDs and positive count, a continuation names the last emitted ID. If terminal IDs stay fixed across requests, the next candidates are exactly the remaining IDs and strictly fewer, even if session fields change. |
| `V2.Pages.firstException`, `envelope`, `defaultItem`, `Pages.defaultList` | [Sizing](../../../spec/V2/PagesBudget.lean) charges compact session bytes plus one, reserving 4 KiB for the reply. The first item bypasses the byte budget, not the count. An oversized single item may still lead to an error. |
| `Pages.defaultList`, `defaultSubscribe` | Given the item and envelope bounds, the compact [list and fresh subscription replies](../../../spec/V2/BudgetJoin.lean) selected by dispatch fit the default frame. Compare [page members](../../../spec/V2/PageJson.lean) with and without a cursor. |

Inspect [the adapter](pages.py) against [membership](../../../crates/server/src/registry/runner.rs), [registry](../../../crates/server/src/registry.rs), [session](../../../crates/server/src/session.rs) and [control](../../../crates/server/src/control.rs). Review the omitted context before refreshing the digest. The adapter owns range keys and expands method pointers into closures to avoid unsupported lifetime relations. It moves the shared-handle clone into terminal selection and gathers handles before the loop. The [index model](Model/FunsExternal.lean) supplies ordered map lookup and range and runs the extracted filter callback. This assumes key order agrees with Rust, stable membership, pure selection, identity-preserving handle clones and successful locks and allocation. Gathering handles does not read sessions.

The adapter requires the exact `pwd_path(&live.term.pwd())` call and supplies the normalized result. The other inputs supply screen values, current command, resolved records and selected attention. Check their producers separately. The shared Aeneas string conversion uses a 32-bit byte bound on title and path before truncation. Live ring lengths must fit usize and stream offsets u64. The edit callback returns its session by value. The trace observes its result, the explicit emit and reply calls, not dirty tracking, pending events, parking, publication or delivery. For the stopping branch, compare the extracted `internal` in pages.rs with registry.rs. The adapter specializes the display argument to `&str` and uses `into()` for the diagnostic. [The shared error projection](PagesView.lean) maps the returned code to [`LabelError.code`](../../../spec/V2/Pages.lean). The proof ignores diagnostic text.

[The projection](PagesView.lean) checks named fields directly against the generated message, including nested records. Swap only kind and app in `Pages.record`. The observation and the reply both use that helper, so `Pages.session` alone can still pass. Require both `Pages.projection` and [the inspection example](PagesExample.lean) to fail. The latter also catches an encoder that writes the record kind to the app field.

Compare the [Session object](../../../spec/V2/SessionJson.lean) with the [wire fields](../../../crates/proto/src/message.rs). `Pages.Example.parkedReply` takes the page selected by LIST and checks the ordered reply object. Keep the next ID, omit absent optionals and truncate the title `aé` to `a` under a two-byte limit. This checks the model on that observation, not Serde.

Page proofs require a successful codec with the stated encoded lengths, and the sum of all candidate charges to fit usize. The compact reply model includes escaped next ID, optional subscription counters and request ID. `Envelope` requires IDs of at most 36 bytes and decimal fields of at most 20 bytes. The default bound assumes the advertised text and argument byte limits, no more arguments than the control byte limit, and at most 384 KiB of other encoded material, including attachments and attention. These are sufficient conditions, not a proof that every writer, restored file or serde implementation meets them. Check [large pages](../../../crates/server/tests/limits.rs) separately.

Challenge [the examples](PagesExample.lean) in a disposable checkout. `Pages.Example.defaultReplies` runs list and a fresh subscription on the same parked session at the default page and frame limits. It supplies the compact model bytes (201 for this item), not Serde. Drop a byte from the supplied codec or make the first page empty; each change should break the example. The other examples use a one-byte codec to isolate paging. Cut at one item, skip the pipe and resume at the interactive command. With two bytes of label room, accept `é`; reject `éx` even for a missing terminal. Change `bytes > budget` to `>=`, skip the first over-budget item, expose records in list or suppress them in inspect. Change `Internal` to `LimitExceeded` in the `internal` helper in registry.rs. Check that the new code reaches the translated helper and breaks `Pages.label`. Re-extract each changed branch, reviewing any digest mismatch first. Require the affected proof to fail, then restore it and rerun. On real Rust use `list_pages_by_id` and `a_label_change_is_announced_and_limited` in [control tests](../../../crates/server/tests/control.rs).

### Event publication

Check [the event contract](../../../PROTOCOL.md#events) against [typed offers](../../../spec/V2/Publication.lean), [the registry](../../../crates/server/src/registry.rs), [session effects](../../../crates/server/src/session.rs) and [attachment teardown](../../../crates/server/src/attach.rs). A pending event is not yet numbered. A subscriber's first page may already show a change that gets its number later.

| Claim | Result |
| --- | --- |
| [Retirement](PublicationRetirement.lean): `retirement`, `lateChange`, [`suppress`](Publication.lean) | Retiring a standalone or managed terminal blocks even a stale viewport change. An unsaved completion can leave a command entry but not a terminal. No number, writer attempt or retention change while absent. |
| `variant`, `discriminator`, `coverage`, `envelope` | All 13 Rust constructors map to their own [event kind](../../../spec/V2/EventKind.lean). Check the constructor order against the shared list. Every kind has a Rust witness and the expected protocol spelling. This checks the typed projection, not serde or the fields and reasons of status changes. |
| `commit`, `fanOut` | The gate checks only session changes. An accepted event gets the next number on channel zero. Every subscriber gets one send attempt with the same bytes used for retention. Only successful writers remain, in order. Use the journal bounds above. |
| `subscribeLive`, `firstLive`, `refusedReplay` | Reply and attempted replay precede registration and the next fan-out. Check an empty subscription with a rejected first live write, and a replay refused after its first accepted frame. |
| [Sources](PublicationSources.lean) | Check pending-event order, visible and hidden launches, exit and removal decisions, server attachment handles and closure reasons. Announcement compares title, pwd, attention and current command. It doesn't announce input time alone. |
| [Effects](PublicationEffects.lean) | Check ordered callbacks and an arbitrary list of pending notices. Each command mark precedes its event with the same offset. Check bell intervals against the last emitted bell, truncate both notification fields and request one final announcement if changed. |
| [Pieces](PublicationPieces.lean) and [carry](PublicationOffsets.lean) | Enumerate BEL and ESC-backslash cuts and a single final end. Each valid write passes the requested slice at base plus end. A trailing ESC holds the suffix starting with the first notice at the final offset. Only an initial backslash advances those offsets on the next write. |

Inspect [publication.py](publication.py) and the extracted journal.rs. The adapter splits mutex-protected mutation into lookup, stamp, writer retention and journal update. Aeneas can't translate the complete locked method and serializer. It rewrites terminal lookup's `and_then` as an explicit branch. For IDs whose UTF-8 lengths fit u32, feed the state returned by [Life.withdraw](Life.lean) to the publication gate. The map, handle, error strings, clock and recording writers are [models](Publications/FunsExternal.lean). For any encoder, `commit` joins the stamp and journal at the same pre-update sequence. It doesn't verify JSON, lock ownership, unique IDs, races, delivery or a global snapshot.

Supply each bell timestamp in nanoseconds from one relative epoch. Both [event](publication.py) and [transfer](SnapshotTransfer.py) adapters use std instants for observed Tokio instants. For bells the pinned Tokio implementation subtracts the wrapped std instants with saturation at zero. Compare representable elapsed durations, not absolute clock values.

For event sources supply the caller's snapshots and decisions to invoke each operation. Pending writers record calls, not concurrent publication. `ended` proves the pending suffix precedes the exit. A subsequent removal call adds the same ID. Exit validity requires an exited snapshot with an exit value. The remove-on-exit flag alone doesn’t guarantee a later call: check shutdown, the grace period and retirement separately. Check the loop over pieces and the timing of Ghostty callbacks separately: the adapter observes one terminal write, not its implementation. It doesn't prove that the engine ignores OSC 99, sends progress removal on reset or supplies percentages in range. Mark and report calls are observations, not proofs of command and status changes inside those calls. Allow vector room, in-bounds slices, u64 offset sums and u32 UTF-8 lengths for notifications. Review iterator dispatch in the extracted model: the range uses checked steps. Neither missing overflow step method may be called.

In a disposable copy, project `SessionCreated` to `sessionChanged` and check that `variant` fails. Swap the distinct names for `session_created` and `session_changed`; `discriminator` must fail. In journal.rs after the digest check, disable the terminal guard, invert the send predicate, change the 100 ms threshold or omit the held offset increment. Re-extract each change separately. Expect failures in `suppress`, `visitAll`, `coalesce` or `drainMap`, respectively. In an isolated Rust copy run `cargo test --locked -p server --test events`: disable the stale-change guard, set the threshold to zero or omit the offset shift. Expect the late-change, bell or split-ST test to fail. Restore and rerun.

---
name: verify-clankermux-rust
description: Check Clankermux's Rust guarantees with Aeneas and Lean. Run when changing method classes or permissions, ErrorCode, KEEPS_ATTACHMENT, Event (including variant order), ProgramState (including ACKABLE and can_ack), StatusRecord, StatusReason, Session, Attention, AckParams, Acked, SendParams, SendWait, CreateParams (including Default), RunParams, Started, OnExit, SizePolicy, Stream writes, byte retention, borrowed or owned reads, page context, offsets, marker numbering, eviction, resume decisions, latest_seq, seq_at, markers_after, proto::cap, default limits, serve size parsing and overrides, server::default_config, protocol constants, Task::pull, cloning of Exit or Exited, frame tags, direction, channel rules, payload classification, header encoding, JSON frame encoders, frame parsing, FrameDecoder, standard base64, JSON shape, discovery, ClosedReason, json_char_len, ViewportWire conversions, the binary output layout or any part of crates/clankermux/src/main.rs, crates/server/src/records.rs, crates/ghostty-vt/src/keys.rs, crates/ghostty-vt-sys/src/bindings.rs, crates/ghostty-vt/src/error.rs, crates/ghostty-vt/src/formatter.rs, crates/ghostty-vt/src/terminal.rs, crates/server/src/lib.rs, crates/server/src/pty.rs, crates/server/src/ws.rs, crates/server/src/connection.rs, crates/server/src/control.rs, crates/server/src/attach.rs, crates/server/src/cache.rs, crates/server/src/log.rs, crates/server/src/registry/runner.rs, crates/server/src/commands.rs, crates/server/src/session.rs, crates/client/src/attachment.rs, crates/client/src/connection.rs, crates/client/src/queue.rs, crates/client/src/expect.rs, crates/client/src/vt.rs, crates/clankermux/src/attach.rs, crates/clankermux/src/attach/activity.rs, crates/ghostty-vt/src/snapshot.rs, crates/server/src/wait.rs, crates/server/src/park.rs, crates/ghostty-vt/src/lib.rs, crates/ghostty-vt-sys/build.rs, crates/ghostty-vt-sys/src/lib.rs, vendor/libghostty-vt/LIB_VERSION, crates/server/src/registry.rs, crates/server/src/read.rs or crates/server/src/vt.rs (including tests), or reviewing the proofs and their assumptions.
---

# Verify Clankermux Rust

Replaying the wrong bytes or missing a resize can corrupt a returning viewer’s terminal. Check that a cursor passes both retention checks exactly when the stream can supply every missing byte and marker. Compare reads with the full history and check that writes within bounds succeed. Then check how the attachment loop orders a batch of frames. Separately check the binary layout against the protocol: two ends can agree with each other and still get byte order wrong. Also run [the Rust history oracle](../verify-stream-retention/SKILL.md): it checks reads and marker queries against a complete event log on bounded inputs.

## Run from the repository root

Use Linux x86-64 with Bash, rustup, Cargo, a C toolchain, curl, GNU tar, zstd, jq, Python 3, ripgrep and 10 GiB free. [Setup](setup.sh) downloads the proof tools once per checkout. It verifies the Lean and Aeneas release archives by SHA-256 and uses upstream packages and binary caches. Nothing is added to the default Rust build or CI.

```bash
.agents/skills/verify-clankermux-rust/setup.sh
```

If you ran setup before it installed `rust-src`, add it once to the isolated nightly:

```bash
tools=.evidence/verify-clankermux-rust
RUSTUP_HOME="$PWD/$tools/rustup" rustup component add --toolchain "$(cat "$tools/nightly")" rust-src
```

On each change run:

```bash
.agents/skills/verify-clankermux-rust/check.sh
```

[The check](check.sh) prints its working directory and source hashes. It copies the selected Rust sources and builds the locked regex, tokio, rustix, jiff and proto crates, with Rust intermediate representation (MIR) for rustix and proto available to Charon. The proto source hash enters the build key so an old modification time cannot hide a change. Charon and Aeneas translate the selected Rust. Lean checks:

- [Connection admission, handshake and request envelopes](Conn.lean).
- [Request cancellation, reuse and PTY acknowledgements](Pending.lean).
- [Connection permissions and attachment errors](Access.lean).
- [Stream retention and reads](Proof.lean), [one replay turn](Frames.lean), [batches](Batch.lean), [native cursors](Native.lean), [bootstrap dispatch](Bootstrap.lean) and [reconnect after writes](Reconnect.lean).
- [Shell marks and command history](Shell.lean).
- [Wait positions](Wait.lean), [filtering](Filter.lean), [plain text and its raw positions](Push.lean), [trimming and gaps](Trim.lean), [literal matches](Literal.lean) and [wait search](Search.lean).
- [Read and snapshot caches](#read-and-snapshot-caches).
- [Read text budgets](ReadCharges.lean) and [formatter regions](ReadRegions.lean).
- [Tail and record text](#tail-and-record-text), [plain tail prefixes](Tail.lean), [follow cursors](Follow.lean), [launch](Launch.lean), [shutdown](Shutdown.lean), [session and command lifetime](Life.lean), [command exit files](MarkerFile.lean), [command output](OutputLog.lean), [command selection](Commands.lean), [last command](LastReplay.lean), [viewport decisions](#viewport-decisions) and [event subscriptions](Subscription.lean).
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
- Wait uses default `find` on the prompt deque and default `filter` and `map` for reports. Each of the four pending branches flattens a pair of optional timers and takes the minimum. Check the pair order, empty case and ties against [the library model](Model/FunsExternal.lean). The scalar `core::cmp` minimum is not an iterator call.
- For records, compare `filter`, `map`, `filter_map`, `collect` and `min_by_key` with [the LLBC sites](diagnostics.py) and [library behavior](Status/FunsExternal.lean). The report handler collects a zero- or one-element option iterator.
- `FrameType::from_u8` uses the default `find` on Copied, not the slice override. `Commands::current` uses the default `rfind` on the deque iterator.
- `Connection::permits` uses the default `any` on HashMap values. [The model](Gate/FunsExternal.lean) threads the predicate through the remaining list and stops at the first match.
- `Session::attachments_finished` uses the slice override of `all`. Check that [the library model](AttachmentEndModel/FunsExternal.lean) stops at the first false load and advances past it. `printable` uses default `map` on Chars and `collect` on Map. Check the UTF-8 and control character assumptions [below](#closing-an-attachment).
- `roots` and `Task::fresh` wrap deque iterators in `peekable`. The proof models its logical suffix, not arbitrary side effects. The replay loop uses the default `filter` on the deque iterator.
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

### Carrier decisions

[carrier.py](carrier.py) adds guarded excerpts to the same Gate crate as [connection admission](#connection-admission). Use the [carrier tests](../../../crates/server/tests/carriers.rs) for the sockets and callbacks. The proofs cover these decisions, not the network, filesystem, SSH, TLS implementation or Tokio scheduler.

- Compare [Listener](Listener.lean) with the [CLI](../../../crates/clankermux/src/main.rs) and [server](../../../crates/server/src/lib.rs). Check paths by their observed environment values, empty flags and directory identities. The Unix helper requests 0700 when creating directories and sets the socket mode to 0600. It does not repair an existing 0755 directory. Run a disposable server with a fresh parent and again with a pre-existing parent. Check both modes after connecting. On Linux, read `SO_PEERCRED` on the client socket. Check the server PID and UID against the child you started. Send HELLO from the same UID and require WELCOME. This does not test rejection of a different UID.
- Start after CLI parsing. The guard pins the bare-flag defaults and the relay’s `CLANKERMUX_SOCKET` key. Check the TCP and WebSocket bind arguments, including the shared tailnet address constructor. For WebSocket ports, compare the [u16 library model](Gate/FunsExternal.lean) with the decimal rule, including a leading plus. The proof does not verify Rust’s standard library. If the port parse fails, supply the socket address parse result and loopback test. Supply the first IPv4 address and first address for the fallback check. The listener proofs take the selected IP or failure as input. TLS file paths, certificate domains and copy results are observations. Check relay selection at the `(cli.stdio, cli.command)` match, after `--skill` and `skill show` return. For example, `--stdio skill show` prints the guide without relaying. The proof models completion, not either direction of byte transfer.
- Supply header cardinality and decoded bytes. For scoped proxy access supply the split, UUID parse and canonical display. [Joined](Joined.lean) checks missing, repeated, unscoped and scoped values. [CarExample](CarExample.lean) follows a watch scope into admission. Check the CLI bind argument separately: Rust evaluates the selected IPv4 constant to octets. [Carrier.proxyTarget](Listener.lean) requires `127.0.0.1` and the supplied port. [Carrier.localBind](Carrier.lean) checks an already bound listener given its loopback status. The proxy must authenticate clients, check origins, terminate TLS and replace untrusted headers.
- Supply ASCII-lowercased scheme and authority, the bracket test and the last-colon split of that lowercased authority as in [the origin model](../../../spec/V2/Origin.lean). [Origin](Origin.lean) checks the observed fields, default port removal and allow-list result. [Browser](Browser.lean) follows `HTTPS://APP:443/` through refusal or upgrade, including the original accept time and the HELLO deadline. The scheme character test and forbidden authority characters are modeled inputs guarded against source changes, not extracted predicates. Header decoding, splitting, lowercasing and list membership are observations. The guard pins both timeout expressions. The proof takes the timeout result as input, not a wall-clock guarantee. Rust string slices must fit the u32 bound. The proof does not infer that an arbitrary URL is legal.
- [WebSocket](WebSocket.lean) checks one delivered message at a time. A binary message carries one frame. Ping and Pong do not supply a frame. A rejected frame or capacity failure can select a protocol error, not a guarantee that the client receives an ERROR. Outbound checks the binary wrapper, not delivery or buffering.

In a disposable copy change one default port in [ws.rs](../../../crates/server/src/ws.rs). Require the source guard to fail, then refresh only that digest in the disposable copy and require the re-extracted `Carrier.scheme` proof to fail. Check [Upgrade](Upgrade.lean) and [Verdict](Verdict.lean) when editing the 403 response, accepted instant or access forwarding.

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

### Wait decisions and send.wait

Read [wait.rs](../../../crates/server/src/wait.rs) in three steps. Under the lock, `observe` takes the chunk and saves the fallback. Then `scan` searches without the lock. After relocking, `resolve` checks removal before using the match or the saved fallback. A miss does not resample the clock or session.

| Rust proof | What to check |
| --- | --- |
| [Wait.validate](Validation.lean), [Wait.anchor, Wait.arm, Wait.forSend](ArmProof.lean) | For typed conditions and strings whose byte lengths fit u32, compare the facts or invalid_request with [v2](../../../spec/V2/WaitArm.lean). The regex compiler supplies acceptance and the matcher. A plain wait starts at tick zero. Send takes both the current cursor and the status tick from its session before enqueue. |
| [Wait.ticket, Wait.sendTicket](WaitTickets.lean) | For a fresh serial within u64 and successful enqueue, acknowledgement carries that waiter, timeout and cursor to spawn. Refusal finishes the claim. If cancellation won first, neither late outcome can answer again. See [Pending](Pending.lean). |
| [Wait.spawn](WaitSpawn.lean), [Wait.Example.liveZero, Wait.Example.lateSend](SendExample.lean) | With a successful enqueue and write and no cancellation, check the same waiter, duration, cursor and claim through spawn, resolution, sent and finish. The pending map can have prior entries. These two examples do not prove every completed trace. |
| [Wait.selection](Selection.lean), [Wait.orderedReports](Epoch.lean) | The first eligible report in key order has a strictly newer tick. Model the BTreeMap as its traversal list. Keys must match the records; [AttentionProof.app](AttentionProof.lean) supplies app inheritance through the separately translated Records implementation. |
| [Wait.ackRecord](WaitAckRecord.lean) | Starting from [Session::ack](../../../crates/server/src/session.rs), compare the first eligible record for the same armed status filter on both sides of the edit. [The rule](../../../spec/V2/WaitAckRecord.lean) allows only the targeted `seen` change, even after exit. Supply the two table projections. Eligibility does not mean status wins the wait. |
| [Wait.liveObserve, Wait.parkedObserve](Observe.lean), [Wait.remainingSpec](Outcome.lean) | Compare the [observation](../../../spec/V2/Decision.lean) on a reachable live stream or a parked cursor. Priority after a search miss: prompt, status, requested exit, not_running for impossible conditions, quiet, timeout, pending. The earlier timer wins the recheck. |
| [Wait.removed, Wait.miss, Wait.liveMatch](Resolve.lean) | Given the scan result, removal overrides it. A hit with ordered in-bounds indices and a valid position map overrides the fallback. A live session resolves the raw end against its stream at relock. The library contract for lossy UTF-8 uses [V2.lossy](../../../spec/V2/Lossy.lean). |
| [Wait.livePoll, Wait.parkedPoll](Relock.lean) | With no output condition, translated observation through resolution agrees with [one v2 turn](../../../spec/V2/WaitTrace.lean) even if the session changes before relock. Only removal can override the saved outcome. |
| [Wait.literalTurn, Wait.regexTurn](OutputTurn.lean) | Starting on a reachable live stream, use the observed chunk for the scan and the saved fallback on a miss. At relock, allow removal or a separately reachable live stream. The result agrees with the whole v2 turn and a pending result preserves the search state relation. |
| [Wait.Turn.removed, expired, timeout](OutputTurn.lean) | Removal at relock returns no_such_session even after a hit. On a miss, expiration during the scan leaves the sampled pending result intact and makes its timer ready. An already sampled timeout uses the earlier cursor. |
| [Wait.parkedMatch](Relock.lean) | At a parked relock Rust returns the session cursor. Even assigning the parked marker to every endpoint, the response agrees with [V2.Wait.resolve](../../../spec/V2/Decision.lean) exactly when the raw endpoint equals the parked offset. |

For an output turn, start no later than the stream end and leave room for the retained ring in the search buffer. A literal needs a tracked suffix and 1 to 131,073 bytes. An empty literal fails validation. A regex needs a valid byte-to-offset map. Its engine supplies ordered, in-bounds indices, including equal endpoints for zero-width matches. Check that the matcher passed to the model is the one compiled for the pattern. A parked relock is not a live turn.

[SendExample](SendExample.lean) rejects an empty literal but accepts an empty regex with a supplied zero-width hit. On an empty stream that hit beats timeout zero at (0,0). Removal instead returns no_such_session on the same observation. For literal `AB` the first observation at 0 ns misses, leaving a timer due at 1 ms. The model search ends at the deadline. At 1,000,001 ns the next check, using the returned waiter with a shifted time origin, matches newly visible `AB`. Both examples assume a successful write, not a response from any particular child.

[Two literal witnesses](RelockExample.lean) append `AB`, observe it live, then resolve the same observation live or parked. Matching `AB` resumes at 2 in both cases. Matching `A` resumes at 1 live but at 2 parked. This comparison supplies two different lock states. It does not show a live handle becoming parked. [An empty regex match](ParkedExample.lean) starts and ends parked. It can report offset 0 but a parked cursor at 23. [The restored example](EpochExample.lean) has neither an exit timestamp nor an exit value. Wait still treats a session with no live body as ended.

[decision.py](decision.py) projects the session fields, passes regex compilation as a callback and puts the tail of fallback in an immediately invoked closure. Compare the originals with both generated methods and [the paired Rust checks](verify-wait.rs). The native run compares 2,304 validation and fallback cases, including pending notifications, a restored body without either exit field and a synthetic parked timestamp without an exit value, plus a send status change. It does not exhaust input space. When [pending.py](pending.py) or [plain.py](plain.py) detects a caller change, review validation, locks, arm before enqueue, registration after enqueue, write acknowledgement, cancellation and the async loop in [control.rs](../../../crates/server/src/control.rs) and wait.rs. The guards do not prove order or progress.

[Model/FunsExternal.lean](Model/FunsExternal.lean) supplies a missing type for bare `Option.is_none none` calls and uses Aeneas's operation. Check that only the type, not the test, changes. For the Wait projection, `Option.is_none_or` uses the translated Status operation. `BTreeMap.values` forwards to the Status adapter with the same clone instance. Instant values are nanoseconds relative to the current sample. [Wait.sameClock, Wait.admissible](Epoch.lean) relate successive origins and require representable deadlines. Locking assumes a successful acquisition; the notification token represents identity, not scheduling. Even live, a match cursor need not describe a prefix of the full marker history. After `AB` and two resizes at offset 2, a limit of one marker forces the marker rank at 1 up to 1. [V2.Wait.eviction](../../../spec/V2/WaitTrace.lean) checks that (1,1) is not a genuine replay cursor.

### Repeated live output checks

Use [V2.Wait.run](../../../spec/V2/WaitGrowth.lean) for a finite sequence of live checks. [sampledRun](../../../spec/V2/WaitTrace.lean) alone can match `AB` after seeing `A` and then an unrelated `XB`. [The examples](../../../spec/V2/WaitGrowthExample.lean) reject that sequence under `run` and admit `A` followed by `AB`. Each cut gives the stream at observation and at relock. Supply [stream steps](../../../spec/V2/StreamSource.lean) from an empty stream through the arm, both locks and the next check. A resize during search can change a hit's marker without changing the bytes.

1. [Wait.waitRun and Wait.sendRun](WaitStart.lean) start at a supplied live lock with validated facts. Wait requires an accepted anchor. Send takes the current cursor and record tick at that lock. For both calls use the output bounds above.
2. [Wait.Leg.Align](WaitLeg.lean) relates the two translated sessions to the cut, with the same ring and marker limits. Supply the server occurrence and allocation occurrence of each lock, not just the public session ID. A new process or a new allocation cannot continue this wait even with the same ID and notification token. The labels are evidence from the caller, not wire fields or a proof of Arc identity. Removal can precede observation or happen before relock. Once removed, the session must stay removed.
3. [Wait.continuous](WaitRun.lean) compares the supplied finite trace to repeated translated observe and resolve calls in both directions. Only a pending turn can continue. Carry the returned waiter forward, shift the clock origin, and supply a notification or an elapsed timer before the next sample. Check the final mapping separately from the model: a hit or fallback keeps its fields, a failure keeps its code and a pending turn has no completed answer. [Wait.Example.acrossChecks](WaitRunExample.lean) appends `A` and then `B` on the same translated stream. Both constructors lead to a match at offset 0 with cursor (2,0).

Check times against the supplied ceiling. [V2.Wait.searched](../../../spec/V2/WaitTrace.lean) ties a timeout with an output condition to the end of the scan. Zero timeout allows one check. Expiration during an unlocked search allows at most one more. The trace does not derive timestamps, notifications, record changes, prompt production or physical lock identities from Rust. It does not prove the async loop, cancellation, regex engine, error text, frame budget or delivery.

In disposable copies, use the observed history instead of the relocked history for the marker, reuse the previous waiter on the next check or change just the server occurrence at the second lock of the example. Expect `V2.Wait.relock`, the induction in `WaitRun` or the alignment proof in `WaitRunExample` to fail respectively. In [WaitTrace](../../../spec/V2/WaitTrace.lean), let `finish` return not_running for a pending turn. The final case in `WaitRun` must fail. Put an exit timestamp on the parked example without an exit value. Expect `Wait.Example.restored` to fail.

### Read scope and format

[Read.select and Read.formatOf](Rows.lean) check [the selection rules](../../../spec/V2/Read.lean) for every typed ReadParams. `V2.Read.defaults` gives plain text and the screen with no extra lines. `V2.Read.scrollbackOnly` forbids explicit scrollback, including zero, on every other scope.

[read.py](read.py) extracts [Rows::of and the format binding in read](../../../crates/server/src/read.rs). The adapter returns that binding. Check both uses of unwrap_or_default, the two generated Default implementations and the u32 to usize cast in Model/Funs.lean. Check the invalid_request code, not the diagnostic text: the string conversion model discards it. The digest guards the caller outside those selections. The proof does not select terminal contents, establish availability or cover the cache.

### Read dispatch and replies

Follow [read](../../../crates/server/src/read.rs) from typed parameters to the raw cache result. Invalid scrollback precedes lookup. A live or last-command hit needs no file. Other parked reads open the file and take its device, inode, change time and length before querying the cache. Only the alternate screen and a screen without history call decode_screen. It still decodes the rest of the file when a logical line wraps onto the screen.

[inspect.py](inspect.py) lifts last-command selection, terminal rendering, replay and encoding into arguments of the original function. Compare observe.rs with the source, then inspect the generated read and its closures. Aeneas returns the updated closure alongside the file but omits it from the FnOnce instance type. [The scoped type adapter](Inspect/FunsExternal.lean) adds that pair only for read.closure_3. Check the returned closure, not just the File: [ReadDispatch.writeback](ReadDispatch.lean) keeps the stamp on success and the original field on either failure. The generated caller must pass that field to both cache operations. Do not edit generated Lean.

[ReadProof.read](ReadCall.lean) checks the handler against [V2.Read.read](../../../spec/V2/ReadDriver.lean) with the requested lookup, a session ID of at most u32 bytes, unpoisoned locks and two independently bounded cache observations. On a hit, require the same snapshot for that key and revision, and a prior producer using the same engine, limits and codec. A reused revision alone does not prove this. On a miss, the encoder may fail. A successful encoding within the escaped text budget must fit the u32 string model. The insert charges its actual byte count. Check the updated deque with afterQuery and inserted; [a rejection](ReadEffects.lean) is independent of the insert observation, not necessarily of the lookup. A stale lookup can remove an entry.

[CacheTrace](ReadCache.lean) follows one read cache from the translated constructor through any finite sequence of translated lookups and inserts. Supply successful renders and encodings for inserts, with fixed engine, limits and codec. Check saved against the handler's finish step. A replacement associates the new producer with the key and revision. An oversized insert returns its value but leaves the previous producer in place. In scratch, remove the byte threshold in remember. Require built to fail on the oversized case.

Use resident to check that the first admitted insert yields a hit, while another revision removes the entry. Use forRead to supply the producer and stability premises of read. Only a resident entry matching the requested key and revision needs agreement: rendering now must yield the same text, truncation flag and reply metadata. No such condition applies to an absent entry or a different revision. This does not prove that locks serialize a real execution into that history or that revisions, session IDs and file stamps guarantee agreement.

[ReadHelpers](ReadHelpers.lean) compares command selection on a reachable ring or a parked session and replay against the same supplied engine. [ReadFormatter](ReadFormatter.lean) checks selection and formatting options with the observed rows. The callback handoff, remaining formatting loops, engine, file contents, metadata and stable observations are assumptions. The caller proof does not verify scheduling, locking, allocation or persistence. [ReadSender](ReadSender.lean) and [TailSender](TailSender.lean) check typed result objects and error codes, not the error text, serializer, full frame size or delivery. The tail and record results require their respective filter and caller relations.

[read-native.py](read-native.py) pairs both read bodies with the same projection, real cache and Unix metadata. [The 211 cases](read-native.rs) compare callbacks, keys, revisions, errors and JSON bytes. Check which callbacks hold the session lock. Live rendering and last-command selection borrow the session. Replay, parked decoding, encoding and insertion run after the lock is released. The pinned proto-only build uses to_string with a get wrapper. The runner repeats the trace with the codec build’s `raw_value` feature. It compares both [Writer](../../../crates/server/src/connection.rs) calls on each successful `Arc<Box<RawValue>>` from the original function with a separately framed, typed reply or error. It checks the 37-byte envelope at `i64::MIN`, signed ID extremes and zero, limits just below, at and above the payload length, and fallback at zero. The stand-in send records each frame and returns false. These comparisons cannot detect a projection error common to both sides.

In scratch, drop the parked stamp, ignore a hit, advance the insertion revision or charge characters instead of bytes in observe.rs. Rebuild the pair and require trace disagreement. Restore and rerun. In a separate copy change the successful closure to leave key.file empty. Regenerate Inspect and require the stamp or dispatch proof to fail; check that it passes again after restoring the source.

### Read text and formatter regions

A byte of UTF-8 and a byte of escaped JSON need not cost the same. For example, the string `Aé\n` takes four UTF-8 bytes and five escaped bytes, excluding the quotes. With budget four keep `é\n`, not a suffix starting on the second byte of `é`. [ReadText.lean](../../../spec/V2/ReadText.lean) uses the escaped content budget as input. It does not prescribe the reply margin or prove that the envelope fits the frame.

| Claim | Check |
| --- | --- |
| `V2.Read.wholeOrScalars`, `fitSuffix`, `noCut` | Choose the longest suffix of LF-inclusive lines that fits. If none fits, keep the longest fitting suffix of Unicode scalars. Preserve fitting text exactly. |
| `V2.Read.bounded`, `boundary` | Every successful model answer fits. VT and HTML start at a later fitting row, or give empty text at the end, with an oversized predecessor on ordered inputs. Without monotone costs this is a local boundary, not necessarily the earliest fitting row. |
| `ReadCharges.table`, `lookup`, `scalar`, `utf8`, `sum`, `jsonLen`, `fitsJson` | For any UTF-8 string with u32 byte length and usize escaped cost, json_len and fits_json succeed. Check each lookup, the iterator sum and both length shortcuts against V2.Json. |
| `ReadCharges.whole`, `fragment` | One candidate line or one scalar. Require room for the new total in usize. For a line require at least its byte length before the current start. For a scalar require line length at most text length and the given byte index inside that line. Check both the charge and drain position. |
| `V2.Read.logicalLinesSelected`, `ReadRegions.historyStart` | Walk back to the beginning of the line crossing the screen edge, then count only earlier line starts. Stop at row zero. A failed query returns an error. |
| `ReadRegions.select`, `options` | Given the results of terminal queries, choose the right start or error, excluding LastCommand. Check FromRow, unwrap, trim and the selected format, including hyperlink as the only enabled VT extra. |
| `ReadRegions.probe` | Ordered u32 row bounds, nonnegative i32 probe, fitting ≤ budget < oversized. Stop at width zero or one. Otherwise the chosen row is strictly inside, even with saturated multiplication. Rust uses usize saturation; instantiate the model's search at 64 bits. |

Compare [read.rs](../../../crates/server/src/read.rs) with [readtext.py](readtext.py), readtext.rs and regions.rs. Review the omitted context when the hash changes. The extractor uses named boundaries. For a whole line it copies the charge check and the update after the scalar fallback, not the fallback itself. None means only that the full line did not fit. For a scalar it copies the inner charge, break and update. The region adapter copies the row selection, options and one probe, including its break. Opaque terminal observations, error conversion and diagnostic erasure are [contracts](Regions/FunsExternal.lean), not a terminal implementation. Left out: choosing blank-screen fallback, inserting LF, iterating in reverse, computing the checked screen end, running the row-search loop and passing its results to the engine. Keep [read tests](../../../crates/server/tests/read.rs) for these paths.

For a screen read, supply the screen top and each [wrap continuation](../../../crates/ghostty-vt/src/terminal.rs), not a preselected row. [HistoryRows.lean](../../../spec/V2/HistoryRows.lean) counts earlier line starts. Count row zero even when it continues a lost line. With top 7 and continuations 2, 4, 5 and 7, expect starts 6, 3, 1 and 0 for scrollback 0 through 3. A missing row 5 matters for scrollback 1 but not 0.

The pinned Aeneas rejects the two consecutive loops in `history_start` with “Breaks to outer loops are not supported yet”. To reproduce, substitute `history_start` for `selected` when writing regions.rs. The projection moves the second loop to a helper at `let mut counted = 0;`. Compare [the translated loops](ReadRegions.lean) against the model and [the split against the original](verify-readtext.rs) on 94,216 queries, including missing rows and usize::MAX. This is a bounded check of the split, not a proof of the transformation or the engine. In a copy of terminal.rs, change `row > 0` to `row > 1` in the first loop or `counted < lines` to `counted <= lines` in the second. Re-extract Regions. Each change must break its own loop proof.

[Lossy decoding](../../../spec/V2/Lossy.lean) preserves valid UTF-8 (`V2.validText`). `V2.damagedText` illustrates replacement of malformed subsequences. This does not verify the Rust conversion or Ghostty.

[Utf8Width.complete](Utf8Run.lean) checks every byte list against [V2.lossy](../../../spec/V2/Lossy.lean). A Lean loop runs a projection of one turn of the extraction nightly’s `Utf8Chunks::next`. It appends the original bytes on success or U+FFFD on failure, then advances by the translated count. [Utf8Width.converted](Utf8Damaged.lean) relates each turn to the model. [The decoding law](../../../spec/V2/Utf8Tag.lean) covers truncated input.

From the repository root after setup, find the two guarded source files in the isolated nightly:

```bash
tools="$PWD/.evidence/verify-clankermux-rust"
sysroot=$(RUSTUP_HOME="$tools/rustup" rustup run "$(cat "$tools/nightly")" rustc --print sysroot)
sha256sum "$sysroot"/lib/rustlib/src/rust/library/core/src/str/{lossy,validations}.rs
```

Compare [chunk.py](chunk.py) and the generated utf8step.rs with those files. The projection starts the count at zero, turns each `break` into a count and failure flag and extracts two lead/second-byte matches as predicates. [The step proof](Utf8Advance.lean) checks every byte tuple. Lean supplies the width from the extracted table and zero for missing lookahead. In a scratch copy, lower the E0 second-byte floor from A0 to 80. Refresh only the file guard and check that Utf8Width.second fails. Change the loop to append one replacement per rejected byte and check that Utf8Width.suffix fails.

To retry the library calls, extract wrappers with `--include core::str::lossy::_::next` or `--include alloc::string::_::from_utf8_lossy`. The pinned tools leave both calls external. With `--include alloc::string::_::from_utf8`, Aeneas fails in `alloc/src/raw_vec/mod.rs:627`. The proof excludes Rust iteration, unsafe slicing, allocation, strict decoding and source identity with the release compiler.

Check Charges.llbc and ChargeValues.llbc against the same source. Aeneas fails on the byte-to-char cast in the table initializer and rejects a constant array when Charon evaluates it. [charges.py](charges.py) takes the 256 values from the second, evaluated extraction. The first keeps that table opaque but translates the actual closure and calls to map and sum. Check both default dispatches in Charges.llbc: map on str::Bytes and sum on Map. [The byte iterator](Charges/FunsExternal.lean) supplies every byte in order. [The shared model](Library.lean) runs the closure and sums with checked addition. Nonnegative totals fit regardless of summation order. The scalar helper model sums the extracted byte costs on UTF-8. Keep the exhaustive comparison of proto::json_char_len and compact Serde with V2.Json. That is a check, not a proof of Rust's char match.

To try the full functions, replace the Charges roots with `--start-from crate::fit_json` or `--start-from crate::newest_lines`, keeping the opaque byte table. The pinned translation fails on SplitInclusive.next_back in fit_json and strip_suffix in newest_lines. For from_terminal it rejects ends_with, or nested closure borrows with optimized MIR. [ReadTextCases.lean](ReadTextCases.lean) and [the native comparison](verify-readtext.rs) exercise unmodified fit_json and newest_lines on 824 strings, 1–4 requested lines and 7,993 total budgets. Include all lengths 0–3 over nine scalars covering LF, escapes and one- through four-byte characters, plus four longer samples. This does not prove either method on arbitrary inputs.

In a disposable check directory, change the copied server-read.rs immediately before running [readtext.py](readtext.py). The earlier [read.py](read.py) guard would otherwise reject these edits before extraction. Restore the original source between mutations and re-extract. Initialize non-ASCII costs to two (`é` must cost two total), make the final budget check strict (`A` fits one), remove the start decrement or move the scalar offset up by one. Expect the matching proof and the native check to fail. Replace nth(lines - 1) with nth(lines): one line of `\nA` should give `A`. Move History to row one, disable VT hyperlinks, or switch to bisection one probe early. On probe 2 with bounds 65 and 75, costs 20 and 0 and budget 8, expect row 71, not 70. Each change must fail its own region proof. Test omitted glue separately: changing LF insertion must fail the context check.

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

### IDs across starts

A well-formed UUID can occur twice. [The rules](../../../spec/V2/Identity.lean) count assignments, not currently visible terminals. Keep two histories, one of starts and one of successful `create` and `run` assignments. Do not forget a name after retirement, removal or restart. Loading a saved terminal does not issue a new name. Compare strings exactly. For disk isolation also reserve the keys of skipped directories, loaded sessions, logs and exit markers, even when their provenance is unknown.

- [IdentityProof.welcome](IdentityProof.lean) follows the assigned incarnation into a fresh connection and its typed WELCOME. Given a v4 draw outside all prior epochs, `foreign` checks a first subscription with an old epoch and any sequence against the translated selector. Repeating a draw could instead permit replay at zero on an empty journal.
- `history` characterizes the condition on the supplied names. `create` and `run` connect the assigned ID with [launch](Launch.lean), the new terminal's ID, [session projection](PagesObservation.lean), returned ID and registry slot. Use the launch and projection bounds. The other session fields, locks, stable handles, I/O outcomes and sequencing between slices are inputs. A rejected launch does not register. The model supplies a candidate even on paths that never ask for one.
- `recovered` checks the map after every supplied list of selected files, using keys whose byte lengths fit u32. [IdentityProof.afterStartup](IdentityRestore.lean) runs the translated startup loop in selection order. Each decoded file feeds the restore callback. Its inserted session supplies the ID for the projected map update. Compare the final map with the identity fold. `registered` checks the slot and supplied handle after one insertion. `sameDirectory` ties the chosen leaf to its own directory and decoded file, even when another directory has the same generation number. Supply stable directory and header observations, well-formed typed metadata and loader bounds. This proof ends at the recovered map.
- `Example.createAfterStartup` uses the same limits for restore and launch. It starts a default terminal without logging, as in `Example.afterRestore`. At its key, the new handle wins even if a terminal was restored there. All distinct keys retain their slots. This example checks registration, not admission on a carrier or a successful create under arbitrary limits. `Example.pipe` checks both log creation outcomes before any command registration.

Compare [the adapter](identity.py) with [the registry](../../../crates/server/src/registry.rs). Direct translation encounters a coroutine in `new` and a higher-ranked lifetime in `prepare`. Each `uuid::Uuid::new_v4().to_string()` result is an independent input, not necessarily distinct. Check both calls before updating the digest. The adapter keeps identity fields, passes the locked map by reference and projects shared sessions to their contents. [Map insertion](IdentityModel/FunsExternal.lean) uses the lifetime proof's replacement rule. The handle function assigns a token to each restored ID. Use distinct tokens for distinct live instances. Token equality alone does not establish shared pointer identity. Neither insertion model executes a mutex operation. No proof of entropy, formatting by the UUID crate, filesystem protection, serialization or delivery.

In a disposable checkout, replace each generated ID, terminal ID, restored ID or restored map key in turn with `String::new()`. Require the guard to stop. Review the new digest and rerun just the IdentityModel block with the mutated registry.rs. Allow unused variables in those mutations. Expect `boot`, `issued`, `terminal` or `install` to fail. Separately supply the same valid v4 UUID twice. Check a reused restored name without logging, an occupied log path and an exit marker without a log. A failed log creation alone does not enforce nonreuse. Restore and rerun.

### Starting a terminal or command

A plain run has a result watch but no screen. An interactive run gets a screen but does not park it. Compare [the launch rules](../../../spec/V2/Launch.lean) with [the Rust refinements](Launch.lean), the generated launch.rs, [registry.rs](../../../crates/server/src/registry.rs) and [runner.rs](../../../crates/server/src/registry/runner.rs).

| Claim | Check |
| --- | --- |
| `LaunchCheck.defaults`, `prepared`, `check` | Check the shell and home fallbacks, cwd and argument byte limits, a nonempty argument list and NUL rejection. Validate environment values before dropping overrides of inherited keys. The limits apply to UTF-8 bytes. Require the argument sum, individual strings and paths to fit usize. |
| `create`, `run`, `launchCreate`, `launchRun` | Check the arguments passed to preparation, including omitted vs empty argv. A run requires a log directory even before the stopping check. On admission check routing to a pipe or the terminal path. Check PTY environment overrides and screen options. `attributes` pins each on-exit and size policy constructor. |
| `started`, `response`, `createResult` | Check the admission, [log](#command-exit-files), engine and spawn outcomes together. For create, a log failure precedes a bad size or label. For run, check which directory the caller selected and match the reply ID and path. |
| `registration`, `parking` | On success check retained files, the [entry and lookup](#session-and-command-lifetime) under the reply ID and the [creation event](PublicationSources.lean). Match the watch and stop token for a command. On failure, the Lean composition leaves the entry map and event queue unchanged. Check the guarded Rust between slices for earlier effects. Check the managed bit and parking gate separately. |
| `plainStdio`, `terminalStdio`, `winsize`, `spawnFailure` | Check descriptor selection and row and column order in [pty.rs](../../../crates/server/src/pty.rs). Check error codes in [spawn_error](../../../crates/server/src/registry.rs). Assume successful descriptor copies. These are requests, not syscall guarantees. |

[The adapter](launch.py) keeps the error mapping and early returns. In the command builder it translates only the program and argument split. The guard covers the calls that pass arguments, cwd and environment to the command and dimensions to `set_size`. Supply the observed engine and spawn outcomes, not the reply codes. [External operations](Launch/FunsExternal.lean) take passwd, variable and path observations after any lossy conversion. Use unique environment keys. Compare lookups, not tree shape. In `check_command` and `prepare`, the models sum the argument lengths, scan argv then cwd, visit environment pairs and thread the retain callback. Inspect the translated callbacks separately from these iteration contracts and the ASCII search used for NUL. A directory supplies the temporary path and file identity on success. Assume tempfile honors the cleanup flag.

Lean sequences the translated slices. `V2.Launch.successfulStart` preserves the admitted command and selected screen, not all fields of an initialized snapshot. For successful registration use an ID that fits the registration bound and a snapshot of the supplied screen with that ID. Check the source between slices before accepting a new context digest, especially the launch token lifetime, handoff of the newly spawned child and order of registration and notification. Neither registration nor file retention proves ID freshness, descriptor ownership, actual cleanup, scheduling or delivery.

In a disposable copy, swap the winsize axes. Check the PTY size for a nonsquare request. With the original sources for earlier guards, substitute server-pty.rs immediately before generating launch.rs. Check the corresponding proof fails, not just source comparison. Restore and rerun.

### Shutdown

Closing admission and finishing commands are separate barriers. Compare [the order and blocking rules](../../../spec/V2/Shutdown.lean), [stop](../../../crates/server/src/registry.rs), [wait_for_commands](../../../crates/server/src/registry/runner.rs) and [ShutdownCheck](Shutdown.lean).

- `schedule`: close admission, cancel commands and wait for admitted launches and removals without a timer. Request one timeout for all command watches. Check final save requests, attachment and connection drains and unlock order. Timeouts are in nanoseconds.
- `refused`, `refusedRun`, `runWithoutLog`, `cancelled`: check the stopping gate and selection of `stop_commands` as the parent token. Assume Tokio propagates cancellation to the child. Without a log directory, run returns `invalid_request` before that gate, not the unconditional `internal` in [the protocol](../../../PROTOCOL.md#persisted-state).
- `registeredWatch`, `registeredExample`: after launch drain returns, supply a snapshot containing the registered entry. If earlier watches have settled and this one is pending, the model waits before seven seconds and skips the pending suffix at expiry. Measure elapsed time from one shared timer origin. A closed watch need not have a result. A join error continues the loop. It does not establish a successful save.
- `save` and `closing`: inspect final save or removal requests and the closing actions for each terminal. Neither a final save nor a released lock guarantees a command result.

[The adapter](shutdown.py) records calls without running futures. The [bridge](Shutdown.lean) composes the translated order, timeout, selectors, wait predicate and join condition. The loops, distinct park and close snapshots and blocking prefix are Lean models. Snapshot membership and order, the link between the child token and the registered token, watch observations, join outcomes and elapsed time are supplied. Check the original await points, locks and timeout scope before changing a digest. Task progress and signal delivery are not proved.

In disposable copies, change STOP_AFTER from five seconds to four. A blocked result watch must now time out one second earlier. With the changed runner.rs just before generating shutdown.rs, check `ShutdownCheck.schedule` fails. Restore and rerun.

### Tail and record text

A ring split is not a page boundary. [V2.Tail](../../../spec/V2/Tail.lean) folds raw bytes through the [escape scanner](../../../spec/V2/Wait.lean), keeps the last resumable point and charges compact JSON content. A cut skips the partial line through LF or up to ESC. An escape interrupts a partial character. CR emits LF; a following text LF emits nothing. A sequence ending after CR can hide it from the next page, so the filter can read past the requested count or return an earlier point as pending.

- `split` checks both halves against their concatenation. `stepFits`, `foldFits`, `settled` and `bounds` check every byte string and budget, including zero. The content fits and consumption never exceeds the input. Unfinished implies a live stream and an unread suffix. `progress` checks successful pages: an incomplete page advanced and still has bytes left. `recordFits` checks the final, uncut window. This is not a bound on the encoded reply.
- [Tail.chunks](TailStream.lean) feeds the actual translated `read_slices` and `byte_before` results to that fold. Require a reachable history, total length in u64 and a nonfuture offset. `scanByte` checks Text, Escape and Sequence against the model. `plainRun` joins the constructor and [fast path](#plain-tail-prefixes) to a whole model run for uncut printable ASCII excluding quotes and backslashes, with positive raw allowance and room in both budgets.
- [Tail.plainPage](TailStream.lean) checks the uncut fast path for any split of printable ASCII without quotes or backslashes when both limits allow all bytes. `fast` skips empty slices and uses the translated `plain_window` and checked count addition on each nonempty slice. The second call sees the first call's state, still in Ground without pending UTF-8 or a cut. The page uses that output and count, with no unfinished group. This models the loop's fast path, not the Rust loop itself.
- [TailCaller](TextFilter.lean) checks the default and zero limit, frame allowance after capping and subtracting 4096, parked pages, live past-end and no-progress errors, retained-start clamp and all returned fields. Give `livePage` the observed filter and count. Require start plus consumed to fit u64. The [adapter](TextFilter.py) takes the frame size, stream end and retained start instead of reading the registry and stream. `Tail.filtered` composes the extracted limit, cap, two-slice read, preceding byte and live reply around **the model filter**. For a valid cursor and positive limit fitting usize, the model count fits usize and the offset sum fits u64. It uses the observed text, count and pending bit, not the filter’s internal state. For the decomposed loop, see `Tail.liveRun` below. Lookup, locking and blocking remain outside both checks.
- `cost`, `emit` and `interrupt` check the translated charge, output, pending bytes, previous byte, cut flag and scanner state. Start with the correct content charge for the latter two. Leave usize room for the next charge (three for interruption), representable string length and successful allocation. [String push](TextFilter/FunsExternal.lean) is a library model. Scalar lengths reuse the [byte costs](Charges/FunsExternal.lean) checked by [ReadCharges.charLen](ReadCharges.lean). Keep the [exhaustive scalar probe](verify-wire.rs). [Vt](TextFilter/TypesExternal.lean) reuses the stream translation; check that neither method changes it.
- [TailCaller.input](Ground.lean) checks every byte handed to ground, including one that interrupts a partial scalar. The output, previous byte, cut flag and pending bytes agree with [Text.input](../../../spec/V2/Tail.lean); the VT state is unchanged. Start with the exact JSON content charge and leave room for nine more bytes. [Text.buffered](../../../spec/V2/Buffered.lean) preserves the required partial-width bound.

[The loop proof](TailLoop.lean) compares filter output, consumed bytes and pending state with [V2.Tail.run](../../../spec/V2/Tail.lean) for any byte list and split. Start with a list whose length fits usize and leave nine bytes above the JSON budget for checked additions. The frame margin provides that room.

1. [Tail.burst](TailStream.lean) compares a translated plain_window call with a fold over just the accepted prefix. Never feed it bytes across the split. Require Ground, no pending scalar, cut or CR, and remaining raw allowance. A positive count advances past that prefix. At zero, pass the returned filter to the slow step. [TailCaller.unchanged](TailLoop.lean) proves that all fields still match, including the preceding byte that controls CRLF. The saved position before the batch can differ from the last saved position of a byte fold. Either the next iteration replaces it or settlement returns the current position.
2. On no batch, [TailCaller.slow](TailByte.lean) checks one iteration of the byte path: when to save the current point, stop at the raw limit, feed the scanner, hold a CR boundary across escape sequences, interrupt UTF-8 or roll back an over-budget group. Either this iteration stops or it preserves the invariants needed for the next call.
3. At the end of the slices, [TailCaller.settle](TailEnd.lean) checks the live pending result, final replacement, cut and budget rollback. The saved size is the exact UTF-8 length of a prefix. A run that stops early need not retain a matching JSON charge in its temporary filter.
4. [Tail.liveRun and Record.recordRun](FilteredPages.lean) use the resulting text and count, including short and incomplete runs. Tail starts with the translated ring slices and preceding byte on a reachable stream, a valid cursor and a positive request fitting usize. Record takes any selected file window, including an empty one. The full-count call identifies the input even when the actual count makes the handler reject a short run. The registry observation, blocking calls and OS read remain outside this proof.

Aeneas does not translate the generic iterator. [TextFilter.py](TextFilter.py) extracts the single-byte arm with ASCII batching disabled, and the end of the loop, with the mutable position, boundary and CR passed explicitly. Check those fragments, [the eligibility and chunk driver](TailLoop.lean), the [plain prefix](Tail.lean) and the [scanner aliases](TextFilter/FunsExternal.lean) against [the original loop](../../../crates/server/src/read.rs). This decomposition and the correspondence between the two Filter types are assumptions. The proof uses the translated scanner to answer both the state comparison and feed.

Compare [read.rs](../../../crates/server/src/read.rs) with tail_native.rs and text_filter.rs. The adapter passes U+FFFD and the C1 endpoints as arguments because Aeneas cannot extract these character literals. Check the constants at both call sites and the two lifted library expressions, byte-to-char conversion and decoding the first scalar of a complete UTF-8 candidate. The latter receives exactly the width selected by the leading byte, so a successful decode has no trailing bytes. Check the full source before refreshing the digest. Import Marker.Types before TextFilter.Types to keep the generated ErrorCode discriminants distinct. [Lean vectors](TextFilterOracle.lean) and the [Rust probe](TextFilterOracle.rs) compare 13,464 cases at all 74,664 two-slice splits, including the unmodified text filter, the lifted loop and the extracted parts in a Rust driver that shares [the plain window adapter](read.py). This tests the decomposition; it does not prove the adaptation itself. Reproduce the translation limits with the TextFilter block on tail_native.rs instead, selecting just `--start-from crate::_::ground` (Unreachable), `crate::_::interrupt` (non-ASCII literal) or `crate::_::emit` with `--include proto::frame::json_char_len` (unsupported switch). For `run`, add a private wrapper taking a mutable filter, two slices, two usize allowances and a bool, returning `f.run([a,b], max, budget, ended)`. Select the wrapper: Aeneas rejects continue to an outer loop.

[PlainExample.lean](PlainExample.lean) runs both translated plain paths at exact fits. Read `fghijklm` from 5 to 13 across a split at 3 with a 4104-byte frame. Read a completed `AB` record with a 4098-byte frame. Lower each limit by one and check that its proof fails.

[FilterExample.lean](FilterExample.lean) checks the replies in `incompletePage`, `invalidCounterexample` and `controlCounterexample`. For `pending`, read the same two bytes three ways before appending the missing continuation. For `windows`, supply identical bytes to a stream with a translated exit marker and to a completed log. Check every ring split, the bytes consumed and the projected text of both replies. Try changing the pending offset or the returned text in either witness.

[TailRules.lean](../../../spec/V2/TailRules.lean) tests necessary consequences of the [tail rules](../../../PROTOCOL.md#control), independently of the scanner. These are counterexamples, not changes to the protocol:

- `incompletePage`: write hex 41 C3 to a live stream. With a one-byte limit, the first page returns `A` at offset 1 and says incomplete. Resume immediately: the page is empty, complete and still at 1. The next call did not return more. At limit two the first page already says complete. Append A9 and resume at 1 to get `é`.

- `invalidCounterexample` and `controlCounterexample` extend `literalReadings` to both live and recorded windows. With room for all three replacements, E0 80 80 gives one U+FFFD instead of one per invalid byte. In `a ESC ] x x ESC [ 0 m b BEL c`, the scanner treats the second ESC as starting CSI. The result is `abc`, not `ac` as the rule to skip OSC through BEL or ST requires. Neither CAN nor SUB occurs. Test both inputs with `tail` and a completed `record` window.
- `lostPredecessor`: write CR LF, then read one byte. Append A and resume at one. A two-byte ring lost the preceding CR, so the second page prints another LF. Neither page reports truncation. With three bytes of storage the LF stays suppressed.
- `cutResume` and `changedOnResume`: write X A B C CR ESC [ to a six-byte ring. Read from zero, append K LF and resume at five. The skipped CR suppresses LF on resume. A fresh truncated read emits LF. This rules out general page reassembly after eviction.

To challenge the claims, change one branch at a time in a disposable server-read.rs. Check the digest first, then refresh just the copy of [the adapter](TextFilter.py) after review. Run the TextFilter block through translation, the affected audit and the native probe separately. Reject one instead of zero, increase the margin by one, invert parked truncation, reject at the live end, take the minimum with the retained start, ignore unfinished or return Internal instead of LimitExceeded. Push X instead of the scalar or set the cut flag on interrupt. Each change should break the relevant proof and probe. With a frozen charge table, charging one for a quote in proto::json_char_len affects the native comparison, not the proof against the modeled helper. Regenerating the ASCII table with that change also breaks `ReadCharges.table`. Change the helper’s cost for U+00E9 instead to leave the table alone. Reject exact fits in run, emit C1 or invert the final pending test. Require the step proof or settlement to fail as well as the native comparison. Passing X instead of U+FFFD at the lifted call tests the adapter with the native probe alone. Restore and rerun.

### Removal drain

Check the [tracker intervals](../../../spec/V2/Admission.lean) against
[the Rust call order](ExitAdmission.lean). The launch tracker never
reopens. Acquire a token before each stopping check: request, expiry
after sleep, and the first automatic erase after exit publication.
No token for keep or for grace sleep. Check the synchronous
`TaskTracker::spawn_on` registration on the registry creator’s runtime
before parent drop, including after close. On immediate removal with a
busy save lock, check the caller need not enter a runtime. Drive the
creator until shutdown finishes. A parked creator can delay shutdown
indefinitely. Runtime destruction, cancellation and panic are outside
this argument. The preexisting grace path still spawns on its caller. A wait observes a closed, empty cut, not necessarily zero tokens
when it returns. A later check can only reject. Supply all intervals,
atomic order, drop scopes and successful task and lock operations.
The clock embeds program order, not a deadline. [The ticket
adapter](AttachmentEnd.py) pins the exact admission scopes and translates
the decisions and ticket handoffs, not Tokio or Rust drop semantics.
Rejection does no removal work. A deferred request covers scheduling,
not sleep. [The publication adapter](publication.py) projects the first
automatic token, the busy probe and the same-lock child submission.
Check each represented token against source order and its enclosing
scope, including blocked work and losing takes. The winner proof takes
an accepted check and supplies the mark, probe and join positions from
that withdrawal. It does not infer every tracker interval from a process
trace.

[Parking.parkIf](Parking.lean) and [ShutdownCheck.parkIf](Shutdown.lean)
check the [routine save target](../../../spec/V2/Shutdown.lean).
[SaveTurn.begin](SaveTurnProof.lean) omits the registry lookup.
`SaveTurn.rechecked` adds it and `SaveTurn.observed` checks the plan and
schedule against [postLookup](../../../spec/V2/SaveTurn.lean). Supply
the lookup for the same ID after releasing the session guard, not the
slot at either session observation. A marked session still listed during
grace passes the identity check. Compare `V2.SaveCut.graceAndRetirement`
with `Parking.Example.marked`.
A save may start between take and mark, or continue after a successful
lookup. [ExitSave](ExitSave.lean) requires the winner's park lock, mark
that never resets, no reinsertion, and the same guard through retry,
file work and cleanup. A busy probe can also reflect queued nonwriters.
Check no new routine save enters on a stale handle after take and mark;
the existing holder must release before the closed-empty cut. Final
shutdown workers have their own join. There is no guarantee of timely
completion or successful I/O.

Challenge the first automatic token independently of a competing remover.
In disposable copies omit that token, move it after the check, invert
the busy test, compare the current Arc to itself or change the lock passed
to the waiter. Require an extraction refusal or a failure in the
corresponding translated decision or trace proof.

### Shutdown refusals

Check [the error priority](../../../spec/V2/ShutdownGate.lean) and [the projected calls](ShutdownGateProof.lean).
Close the launch tracker with an outstanding token. Keep the connection alive. On a control
connection with logging and a known session, issue create, run, remove, label and a no-op ack.
Expect internal. Now omit the log directory, use a missing label or ack target, and try an
overlong label. These fail earlier. Removing a missing session still gets internal. Try a
restricted connection and an occupied OPEN channel. A registered wait can finish despite the
refusal. Release the token and check the final save separately.

Use bounded strings, a representable configured log path and the projected closed tracker.
Typed validity is an input. The generic edit checks that rejection skips the callback.
For the wait composition require a free ticket serial, a supplied completion and no intervening
change to its pending map. This checks the call sequence, not scheduling, transport or delivery.
For OPEN this block checks only the previous handle. Challenge the priority by evaluating the
label limit after the gate, checking removal after lookup or consulting a different tracker.
Require failures after regeneration as well as guard failures.

### Loading saved sessions

Start with [directory selection and deferred decoding](Recovery/README.md) and
[restored fields and changed limits](Restore/README.md). [Restart.roundTrip](RestartProof.lean)
takes a [capture](SaveCaptureProof.lean) through generation allocation, write, publication,
startup, registration and both initial views. [The rename](../../../spec/V2/Restart.lean)
targets the canonical decimal generation. [The parser](../../../spec/V2/Recovery.lean)
recovers every u64 written this way. A reader can accept `+2` or `02` without
making either the writer’s `2`. Supply a unique greatest retained generation with
regular files, the emitted bytes at both paths and a matching typed metadata decode.
A published error can satisfy these conditions. The trace does not prove durability.

[The example](RestartExample.lean) appends 13 bytes to a new stream, saves a fixed-size
session with no owner, two records and one command, then selects generation 2 under the
same v4 ID. The writer sees generations 1 and 2 after rename. Startup sees only 2.
The capture uses handle 88. The restored handle is a new input. The example checks
both views under any new configuration. It supplies a one-byte screen and a typed
decoder for the emitted metadata, not real codecs or a PTY.

### Save timing and metadata

Check [the time rule](../../../spec/V2/Parking.lean) against [parking.py](parking.py), parking.rs and [Parking.lean](Parking.lean). A touch starts a dirty period and requests notification, or updates only the latest change. The first change still bounds the busy period. Inspect creation, timers, last close, exit and final requests separately.

- [ActivationProof.lastViewer](ActivationProof.lean) checks the last-close condition against [the activation rule](../../../spec/V2/Activation.lean). `Parking.detach` checks forced admission for that candidate. The [attachment](../../../crates/server/src/attach.rs) branch and spawn are source-guarded. `Parking.ended` uses [Life.dispatch](Life.lean) to check the actions after the exit event: none when stopping, a save request for Keep, or a deletion attempt and deferred removal for Remove. This does not check that a task runs or a deletion succeeds.
- `Parking.due` checks both candidate deadlines and the minimum gap. Supply increasing monotone ticks with room even for a losing candidate. `Parking.sameSchedule` needs an unchanged schedule: admission rechecks dirtiness, **not** elapsed time. Queue a forced save ahead of a due task, then accept input after the forced save clears pending changes. The queued task can start another save within five seconds. A positive interval must also survive duration conversion: the CLI accepts `1e-12,2,5,30`, which gives a zero period and a panic in the timer task.
- `Parking.labelOrAck` checks the locked stop test, invoking the supplied edit, touching only on a change to a kept session and requesting changed-only work when not running. Supply the callback result and, for an ack, the changed IDs. The [save state](../../../spec/V2/SaveCut.lean) counts edits separately from screen changes. An ack that marks nothing preserves the save state. Even a repeated label counts as an edit. Rejection skips the callback and does not check the error code here. Neither the schedule nor an edit reply proves which fields reached the file.
- `SaveTurn.begin` uses the [shutdown rules](../../../spec/V2/Shutdown.lean) for routine admission and the final worker. Compare `Parking.admission`, which reads pending changes, with [ShutdownCheck.routine](Shutdown.lean), which takes the dirty bit as input. The turn keeps the held session distinct from the slot. A competing removal can retire the slot before marking that session removed. The final gone test and the subsequent decision to capture or rewrite take separate locks. The [turn](../../../spec/V2/SaveTurn.lean) requires the same instance. It does not infer the same audience, slot, revision or pending changes.

Compare [park_locked](../../../crates/server/src/registry.rs) and [Session::park_file](../../../crates/server/src/session.rs) to [persist.py](persist.py) and generated persist.rs. Inspect the actual call sites, including the snapshot callback, before changing the context checks. The pinned translator cannot translate these coroutines. The projection passes the path, callback values, file and bytes between selected synchronous blocks. Notification, lock operations, the source of timestamps, engine string and capture bytes, task scheduling and the mapping between held instances and observations remain external.

1. On full capture [Persist.archive](SaveFileProof.lean) uses the translated session view, raw records in report order and command export. The [file law](../../../spec/V2/SaveFile.lean) keeps the policy, not its owner. The translated current command comes from the same queue as the export. Never write a PID, attachment list with entries or computed attention. A skipped capture does not allocate a generation. A ready pair requires last generation below u64::MAX even when the wall clock moved backwards.
2. [SaveTurn.pair](SaveTurnProof.lean) matches the file, bytes and next number to the write, including on failure. Check `Parking.captured` and `SaveTurn.ready` together. The first returns the request and consumes an observed result. The second requires a matching translated write and uses its result. Recheck gone after the write and attempt removal even if the write failed. This is a join of calls on supplied observations, not verification of lock ordering, snapshot retry or task execution.
3. A dirty loaded session rewrites metadata, not the snapshot. `SaveTurn.metadata` replaces label and ordered records on the supplied old file and checks publication. If it fails, touch the current schedule, not the one read before I/O. There is no final gone recheck after this path. A successful edit reply is not evidence of durable storage.

Check [SaveCapture.requested](SaveCaptureProof.lean) from a live observation under the session lock. [The adapter](persist.py) specializes the hit and insertion returns from [snapshot_capture.rs](SnapshotCapture.py) to the callback in `park_locked`. The shared snapshot code checks the encoder classification, cache key and revision. Supply a reachable stream, bounded cache and bytes that encode this screen at this revision. Recheck cache freshness at insertion: another session can access the cache between lookup and insertion.

- Match the held handle and ID across observations. Check the label against the capture state, not an earlier request or a later recheck. Assume serialization on its park lock and that the timestamp string and milliseconds describe the same clock read. Keep the save start time across capture and recheck but allow new pending changes. Match the page policy and exit time to the capture state and the allocated generation to the recheck. The two callbacks must pass the original bytes and the file made from the current label, records and command history. An edit can leave cached bytes usable without leaving metadata current.
- `SaveCapture.noLive` checks the early return, not a transition from live to parked. On an encoder error, check retry eligibility. A terminal failure leaves the counter unchanged and checks for removal. The proofs do not run the wake loop or establish progress.
- In a disposable copy clear `file.session.program_status` in the save callback after calling `park_file`. Check the saved JSON for a session with a record. Review the digest change separately. Re-extract and require `SaveCapture.returned` to fail even if `Persist.archive` still passes. Restore and rerun.

### State directories, locks and park files

A save can fail after publication. Compare [the namespace and crash laws](../../../spec/V2/Persist.lean) and [Persist.lean](Persist.lean) with [park.rs](../../../crates/server/src/park.rs). Check the following against the generated operations:

- A nonempty XDG_STATE_HOME wins. Otherwise use HOME and .local/state, falling back to the current directory without HOME. Open the lock with create, not truncate, and use nonblocking exclusive flock. `Persist.conflict` checks the contention result. `Persist.start` follows the acquired handle to an unlock attempt, not an arbitrary server lifetime. The lease model admits a caller only on a vacant lease and successful operations. Even the current owner cannot acquire a second lease. Supply actual OS outcomes consistent with exclusion. A failed unlock leaves the lease held.
- Use exclusive creation for the two staged files. Sync the files and staging directory before rename and the session directory afterwards. A new session directory needs a second barrier. If an earlier attempt created that directory and failed, a retry may skip this barrier. A failed sync or later directory listing can coexist with a visible new generation. Check numeric pruning and staging cleanup separately. The expected iterator diagnostic is ReadDir::flatten in write. Confirm TraitDefault resolution in Persist.llbc before accepting the filtered translation.
- A metadata rewrite reads session.json, changes the two fields, writes a temporary file, syncs it, renames it and syncs the parent. The last sync can fail after rename. Removing the directory ignores I/O errors. Requested modes are not observed modes: umask 0222 can turn 0600 into 0400.

[The OS interface](Persist/os.rs) carries an explicit state through effects. Review [the types](Persist/TypesExternal.lean) and [contracts](Persist/FunsExternal.lean). Each operation consumes a supplied success flag; an empty suffix means success. Supply environment strings, valid path components, directory state, contention on failed lock, parsed entries, path-indexed decoded files and file-indexed encoded bytes. The crash model applies only to allowed retained prefixes under the stated rename and barrier assumptions. It does not establish actual filesystem durability, permissions, path aliasing, JSON fidelity, result feasibility or eventual deletion.

In a disposable state directory create a kept PTY with policy smallest and two final records. Force an initial save. Hold just the save lock, then accept a label and an ack for one record. Poll stop before releasing the lock. The file is still old and late edits, even a no-op ack, must fail. Restart and check the new label and both marks. Repeat running, exited and restored. Only the restored case keeps its generation and snapshot. Queue a forced save before explicit removal of an exited session, then let it proceed; the session directory must stay absent after that save returns.

Challenge fresh translations and the real server: save fixed instead of the selected policy, rewrite the title instead of the label, omit the records, or suppress the final gone branch. The last mutation can recreate deleted files. Also replace min with max in the activity deadline, suppress the failed-rewrite touch and admit shared locks. Check proof failures, not just source guards. Restore the files and run the full check and `ZIG=$(mise which zig) cargo test --locked -p server --test park`.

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

For record, inspect `read.Filter.run` in that model. The text field carries the actual filter inputs: context, bytes, flags and budget (frame limit capped to usize minus 4096, saturating at zero). The consumed count is arbitrary. Unless it equals the entire requested window, record must return Internal. This check alone says nothing about the resulting text.

[RecordText](RecordText.lean) supplies the count from the [v2 tail model](../../../spec/V2/Recorded.lean). `Record.filterCount` proves it fits usize and the translated caller accepts or rejects the window as specified. A successful reply carries the projected text and all the original exit and offset fields. For example, when the retained window starts at LF just after CR, the filter consumes the LF without printing a second line break. In `V2.Recorded.context` the last byte is invalid, so only U+FFFD remains.

For nonempty printable ASCII without quotes or backslashes, `Record.recordPlain` starts from the chosen file window. If it fits the frame allowance, the translated constructor and [plain prefix loop](Tail.lean) consume the entire window. The caller gets that count and its projected reply agrees with `V2.Recorded.record`, including the exit status, truncation and offsets. `Record.selectedPlain` checks the text and JSON content charge. [Record.recordRun](FilteredPages.lean) removes the ASCII and room assumptions for selected windows. First use a full count to expose the original filter arguments. Then run the [decomposed loop](#tail-and-record-text) and feed the resulting count to the translated handler, checking success or rejection against the model.

In scratch, pass None instead of the previous byte to Filter::new in Rust record. Expect `Record.selection` to fail after re-extraction. Dropping it from the Lean projection `Record.filterInput` instead should break `Record.selectedText`. For a file containing `AB` and a two-byte request, a frame size of 4097 yields Internal but 4098 returns both bytes. Lower the margin from 4096 to 4095 and check that 4097 now succeeds. Restore the source.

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

### Send payload and encoding

Compare [payload and send](../../../crates/server/src/control.rs), [the keys](../../../crates/ghostty-vt/src/keys.rs) and [the adapter](send.py) with keyboard.rs, direct.rs and Direct/Funs.lean. Review changes to keys.rs, including the parser and FFI. [pending.py](pending.py) guards the enclosing send order. The check compiles the copied [bindings](../../../crates/ghostty-vt-sys/src/bindings.rs) for key and modifier constants, not the native engine.

- [SendProof.input](DirectOrder.lean) checks [selection](../../../spec/V2/Send.lean) and all returned fields even on invalid requests. Take text, keys and data. Preserve session, paste and the opaque wait identity. Supply key parsing as a function of the actual name and STANDARD decoding as a function agreeing with [Base64](../../../spec/V2/Base64.lean) on the request's data. Text, data and key names must fit u32 UTF-8 lengths. The [library model](Direct/FunsExternal.lean) calls the translated iterator until the first error, or collects every successful key in order. Check default map on the slice and collect on Map in Direct.llbc. The call-site guard catches discarded codec calls that need not affect a pure result.
- `order` uses a parser that records each name. `unknown` checks the first rejected name passed for formatting. The adapter returns a clone of the format argument, not the displayed string. `modifier` checks one [modifier step](../../../spec/V2/SendKeys.lean), including duplicates, with ASCII case folding and the same byte bound after folding. `character` and `textless` check the constructors including shift consumption. These proofs do not establish splitting, key lookup, layout or the actual parser result.
- [KeyVectors](KeyVectors.lean) runs [the key grammar](../../../spec/V2/SendKeys.lean). [verify-keys](verify-keys.rs) compares both static tables and calls the unmodified Rust parser in parser.rs. Resolve the physical key through the binding names in symbols.rs, not the parser's tables. Compare that name, modifier mask, text, unshifted character and shift consumption. Cases include every modifier order on `a` and `+`, each repeated modifier, every scalar through U+009F with and without shift, function keys with leading zeros and selected Unicode strings. These are finite comparisons before encoding. Try restoring `meta` as `alt` or dropping the unshifted base for punctuation in parser.rs. Rebuild the probe and expect a mismatch on `meta+a` or `!`.
- [SendProof.encode](Locked.lean) checks raw bytes, paste with mode 2004 (false on lookup failure), and a fresh encoder even for an empty key list. Give [one terminal observation](Direct/TypesExternal.lean) for the locked span. The adapter adds it to new and paste, and specializes [internal](../../../crates/server/src/registry.rs) to a string. Check every call to encode against the actual press and its occurrence index. Successful pieces must fit usize cumulatively. An encoder failure returns Internal, never a successful prefix. Assume successful allocation. This does not prove the engine, diagnostic formatting, or a trace of side effects.
- [SendProof.pasted](SenderJoin.lean) requires the native result to agree with [the byte rule](../../../spec/V2/Paste.lean) on the given input and mode. Check `V2.Send.embeddedEnd` against a paste of NUL, `ESC [201~`, DEL and LF, with and without brackets. Compare the [engine](../../../vendor/libghostty-vt/src/input/paste.zig) and the wrapper's extra 16 bytes of buffer space. [SendProof.offered](SenderJoin.lean) connects successful selection and encoding through [the extracted handoff](ChannelSend.lean) to [queue admission](#input-queue-and-pty-writes). Supply matching observations of the same running session and a physical completion key. This joins calls, not the control flow between them. Check wait validation, cursor, lock scope and registration separately.

To retry the full parser in the check directory, use the runner's `extract` function, then Aeneas:

```sh
extract Parser --start-from crate::_::parse -- --crate-type lib --edition 2024 \
  --extern ghostty_vt_sys=libghostty_vt_sys.rlib parser.rs
aeneas -no-progress-bar -filter-trait-methods -backend lean -split-files -loops-to-rec -dest Parser Parser.llbc
```

Pinned Aeneas reports “Early returns inside of loops are not supported yet” in `KeyPress::parse`, then “Unimplemented” in `core/src/str/pattern.rs`.

Challenge the proofs after the guards in disposable copies. In direct.rs, swap text and data, clear wait, pass the wrong name for formatting, invert the paste test, change mode 2004 or drop the extension. In keyboard.rs accept a repeated modifier or consume shift when text equals the base. Re-extract and require the corresponding proof to fail. In `twoPresses`, supply the `a` press from the parser comparison (physical key `GHOSTTY_KEY_A`, unshifted base `a`, no modifiers). The second encoding can fail despite the first succeeding. If both succeed with two permits, the queue accepts both bytes under callback 13. Separately swap only the fields in `request`, or change only the index in `environment`; expect the field laws to fail. Run [the input tests](../../../crates/server/tests/wait.rs) for actual engine modes, paste and invalid names.

### Input queue and PTY writes

Compare [session.rs](../../../crates/server/src/session.rs), [registry.rs](../../../crates/server/src/registry.rs) and [the extractor](input.py) with input.rs and write_turn.rs. The existing session and event digests cover the queue and writer surroundings. Review them before changing a digest.

- [InputProof.queue](InputProof.lean) follows the running check through the offer and back to the session. The pinned translator cannot pass a function item to `ok_or_else`. Compare both branches of the only rewrite in `push_input`: the closure captures nothing, calls the same `closed_pty()` on absence and forwards the same arguments on presence. The offset and touch observers stand for the stream end and a call to `touch`, not the clock or a wake. A successful empty unit touches but preserves the last input offset. An inactive session or missing PTY returns not_running. A closed semaphore returns input_overflow. [The result check](InputProof.lean) compares the code and the exact text via [bytesRoundtrip](Conn.lean). An active session with a missing PTY is distinct from a parked or exited session.
- [Queue adapters](Queue/FunsExternal.lean) use a supplied permit count (or a closed semaphore), the requested count as a permit and a sender response for the whole unit. Check [the aliases](Queue/TypesExternal.lean) and the pinned Tokio `try_acquire_many_owned` and `UnboundedSender::send`. The observer must agree for every byte vector, physical completion identity and permit count. Check [unitFields and distinctCallbacks](InputProof.lean) even when the bytes are identical. Compare the permit on the offered unit, not its byte count. [stateFields](InputProof.lean) distinguishes no prior input from offset zero, preserves the touch flag and checks the original PTY and budget. [The budget bound](../../../spec/V2/Input.lean) assumes free capacity accounts for all outstanding units. Neither the sender response nor the proof records channel state, implicit drops or permit lifetimes.
- Check [overlapping failures](../../../spec/V2/Input.lean) after [PTY EOF](../../../crates/server/src/registry/runner.rs). With a running child and a retained queue whose receiver is gone, a one-byte budget gives `not_running` for one byte and `input_overflow` for two. [receiverGone](InputProof.lean) assumes every send would fail. It does not infer when the receiver drops. A send already blocked in the writer has passed admission.
- [WriteProof.write](WriteProof.lean) checks one unit. [The writer observer](pty_writer.rs) replaces the wait and erases the conversion of a write error. Supply the readiness and I/O outcomes, including would-block. Compare the pinned Tokio `AsyncFdReadyGuard::try_io`: even on would-block it calls the closure. [The adapters](WriteTurn/FunsExternal.lean) pop the next outcome and return the closure's updated write log. A [valid finite run](../../../spec/V2/Write.lean) needs room for the trace and cannot write more bytes than remain. [receiptFields and callbackFields](WriteProof.lean) compare the original bytes, readiness tags and write counts, and the supplied physical completion key, count and receiver availability. The caller must link the received key to the sender at enqueue, even when requests reuse a logical ID. The proof records each attempted suffix and counts explicit releases separately from calls on the completion sender. Check their order in Rust. It does not check OS effects or delivery.
- `WriteProof.ordered` composes the turns in a supplied receive order. It does not translate the outer async loop or prove FIFO. In `WriteProof.Example.retry`, short write, would-block and retry attempt `ab`, `b`, `b`. The completion attempt with key 13 fails on a closed receiver and does not prevent the next unit. That unit attempts `cd`, then fails on `d` with no completion attempt.

In disposable generated Rust, clear `done` at the offer or restart each write at byte zero. Re-extract and require the respective proof to fail. Run `ZIG=$(mise which zig) cargo test --locked -p server --test attach --test wait --test control` for input overflow, send waits and PTY closure.

### Channel dispatch

Check [INPUT and VIEWPORT](../../../PROTOCOL.md#input-and-viewport) with two viewers. A connection-local channel number is not a session attachment ID. In [the examples](ChannelExample.lean), channel 7 selects attachment 13, not the first row. Supply the matching engine and a handle already installed by OPEN. The proof takes successive observations; it does not prove OPEN installed that handle or that immutable fields stayed the same.

- [Channel.lean](Channel.lean) follows parsed bytes through routing, the first handle check and the recheck before a write. INPUT has no completion sender. A missing handle drops the frame. A live handle with an invalid VIEWPORT tries to end the attachment before checking write permission. If the handle disappears or refuses the end, the caller falls back to a direct error. The decoded viewport or decoding failure, handle state and end result are inputs.
- [ChannelInput.lean](ChannelInput.lean) checks the queue result and the selected row. Only success stamps the first matching row. Empty accepted input still stamps it but preserves the session offset. Nonempty accepted input sets that offset to the end of output, not the input length. A refused unit changes neither. Check the exact queue diagnostics, including a closed PTY versus a session that already exited. `Receive.Example.rejected` follows that diagnostic to the channel error encoder, given the first encoded length.
- [Receive.report](Channel.lean) checks that the dispatched viewport matches the entire decoded value, including intent. [Receive.delivery](ChannelReport.lean) passes the same validated viewport and attachment ID to the [size decision](#active-window). The earlier running check can succeed while the later lock observes exit. Supply unique viewer IDs, not an assumption that the session stays live. Dispatch rejects a parked session; direct calls to the helper can still record an accepted ordinary report without arming a timer.
- [ChannelSend.lean](ChannelSend.lean) starts at the one-shot pair in `send`. Check the sender in `Some(done)` and the receiver in `written.await`. Supply one key per live pair and a matching received unit, including bytes, permit and key. The translated writer checks the key and send count. The observer assumes that a matching open receiver sees success after one send and failure after a turn that returns without sending. It does not prove Tokio drop or wakeup behavior.
- In `Offer.Example.cancelled`, completion uses key 42, not request ID 7. A fresh wait reuses ID 7. Even if the old result reaches `finish`, it cannot consume the fresh claim. The example does not require the canceled wait to run; the stop branch can return first.

Compare [channel.py](channel.py), gate.rs and size.rs with [connection.rs](../../../crates/server/src/connection.rs), [control.rs](../../../crates/server/src/control.rs) and [session.rs](../../../crates/server/src/session.rs). The adapter exposes locked session values, the selected mutable row and subsequent calls. Charon cannot translate the higher-ranked iterator lifetime here. Compare the predicates and the first-match split; the proof checks the observed row, not object identity or arbitrary concurrent mutations. The joins do not establish payload construction for `send`, lock ordering, actual receipt, timer execution or socket delivery.

In a disposable copy, change the INPUT comparison to select a different attachment or stamp the row on refusal. Expect [gate.py](gate.py) and then [channel.py](channel.py) to reject the edit. Review each changed digest before updating it in that copy. Re-extract and require `Receive.predicate` or `Receive.record` to fail. Run the server attachment and wait tests for the live behavior.

### Last command

[Last.live and Last.parked](Last.lean) compare [last_command_bytes](../../../crates/server/src/read.rs) with [V2.Last.select](../../../spec/V2/Last.lean). No command with output means scope_unavailable, even when parked. A selected command on a parked session gives empty bytes and sets truncation. Live, start at the later of the output offset and the retained start. Stop at the recorded end or the current offset, never past that offset. A reversed range or a start beyond the stream gives empty bytes. Only a start lost to retention sets this flag. Use any command order and offsets, any reachable stream with length fitting u64, and any ring split.

Compare [the projection](last.py) with the Session fields, Body variants and the two generated Rust files. The projection drops fields these functions never read. Inspect Model/Funs.lean for the default MIR of current inside this call. Unlike [the export proof](Commands.lean), this path needs no copied iterator. Check the rev and find dispatches before filtering traits. Charon skips the unused slice find override because its lifetime constraint blocks translation. The call uses Rev over a deque. [The library model](Model/FunsExternal.lean) runs the extracted predicate via next_back and models the two lazy Option callbacks. Check the error code, not the diagnostic.

[Last.prepared](LastReplay.lean) checks replay for every terminal observer. Create with the supplied columns and rows, set the scrollback limit, write the bytes, then format History with the supplied format and budget. A create or set error becomes Internal and stops the sequence. The adapter changes the terminal type to a trait parameter and routes from_terminal to its formatter. It represents display errors by already rendered strings. Review those substitutions and the guarded signatures against [the terminal](../../../crates/ghostty-vt/src/terminal.rs). Last.handoff feeds those successful setup arguments to an arbitrary engine observation and the v2 formatter model. V2.Last.formatted checks the modeled budget and combination of truncation flags. Neither proves the engine, the formatter implementation, current size lookup or the caller's flag update.

In separate scratch copies change the command predicate, drop the retained-start clamp, reverse parked truncation or use the retained start as the open command's end. Swap the geometry, pass the budget as the scrollback limit or format Alternate instead of History. First check the command and read source guards. To isolate the proof, start with original sources, then supply the changed commands.rs or server-read.rs before last.py. Re-run history.py with its reviewed scratch digest if commands.rs changed. Require the corresponding proof to fail, not just a digest check. Restore the sources and rerun.

### Active window

Compare [the size rule](../../../PROTOCOL.md#size) with [the decision and one-step result](../../../spec/V2/Size.lean). Under `latest`, a follow from a different writer while someone still owns the grid must leave even the recorded viewport unchanged. A deliberate key can move the owner without a resize. Check these boundaries in order:

1. [Rendezvous.welcome](Conn.lean) compares the complete WELCOME, including `active-size` on both branches and `session-scoped` only on scoped links. [The gate](gate.py) uses the extracted protocol constant. [The wire probe](verify-wire.rs) checks its spelling and the two intent strings. [The field conversions](Payload.lean) keep the tag separate from size, pixels and profile. See [JSON](#json-and-viewport-reports) for receiver tolerances.
2. [ActiveSize.reportAction](ActiveSize.lean) checks both writable scans, owner, pending source, policy and intent. [The projection](channel.py) lifts the original owner match into `eligible`: Aeneas cannot join the borrowed branches in place. Compare that span with `report_action` and both generated iterator callbacks. The writer IDs come from the locked attachments, not the connection snapshot. The locked helper ignores tagged reports from missing or read-only writers. The dispatcher rejects a valid report on a read-only channel before calling that helper. An untagged report retains the previous coalescing path. In `V2.Size.drag`, the owner or a lone writer can resize from 80×24 to 110×32. With no owner, a second writer blocks that resize. [ClaimOrder.solo](ClaimOrder.lean) keeps a read-only viewer attached and checks the queued report, updated viewport and new timer.
3. [Submission.process](ChannelReport.lean) compares each live branch with `Window.receive` under that lock. Ignore preserves the session, selected row and scheduling flag, without a summary. Delay records and queues, including both intents outside `latest`. An immediate claim consumes pending work without disarming an existing timer. Match the detached row returned by `record` to its unique position. Only the `latest` branch applies immediately: selection reads viewer IDs, not recorded dimensions. Reinsert the returned row when comparing the proposed state. Use an empty target trace and supply the [resize result](#viewport-decisions). The selected dimensions are a request, not evidence that Ghostty or the PTY accepted it. After exit a recorded change can still require publication, but no target or profile is applied.
4. [ClaimOrder.reserve](ClaimOrder.lean) joins a changed claim to the [summary order](#session-summary-order) proof. Use the same locked row for `to_proto(false)` and the same send bit as the submission. [SummaryDrain.claim](SummaryDrainProof.lean) includes queued effects before the direct tail. Its unchanged branch preserves the input queue; it does not empty an arbitrary session. Assume an empty `Session.events` at daemon lock boundaries. Check [the producer inventory](ExitProducers.py): `blank` starts empty, OPEN and close drain in `attach`, ACK and resize use the metadata and control drains, output and exit drain in `registry`, and the timer and changed claims drain in `report_viewport`. A released drain already owns its vector. A failed or equal-grid resize does not flush effects; pixel updates and `set_profile` do not enqueue session events. A held terminal effect is not a queued event. Recheck those callers and effects if a guard trips.
5. [ExitSeal.frame](ExitSeal.lean) allows ignore, queue and immediate claim after exit. [The racing claim](ExitChoiceExample.lean) consumes a displaced recording without moving the exit cursor. [The synthetic overlap](ClaimOrder.lean) starts with owner 2. Writer 1 claims the same dimensions, then repeats. Its publication overtakes an older change. Both published rows show owner 1 and the repeat adds no offer. Match lock samples and batch positions as for every other producer. Neither the lock nor the model makes a claim and the next INPUT atomic.

In disposable Rust, reverse `p.from == from` while owner 2 follows over writer 1's pending report. After reviewing only the scratch context guards, re-extract and require `reportAction` to fail. Negate the recorded bit in the immediate branch: a repeated claim now sends an extra change. `Submission.claim` must fail. Try publishing before unlock or bypassing `changes`; require the source checks to stop it. Never refresh a product digest for a mutant.

### Viewport decisions

Given the attached viewers at decision time, which column count, row count and owner does the server select? Compare [session.rs](../../../crates/server/src/session.rs) with [session.py](session.py), the generated size.rs and [the proof](Viewport.lean). Review the viewer list, current size and surrounding effects before changing the digest.

Trace the inputs separately: [OPEN and close](../../../crates/server/src/attach.rs), [viewport](../../../crates/server/src/connection.rs) through report_viewport, and [resize](../../../crates/server/src/control.rs) through set_policy and apply_report. Both set_policy and remove_attachment also call smallest directly.

| Claim | Result |
| --- | --- |
| `Viewport.smallest` | None exactly when there are no reported viewports. Otherwise both dimensions are lower bounds on all reports and each comes from a report. They need not come from the same viewer. |
| `Viewport.chooseSize` | Explicit resize uses the supplied size and clears the owner under every policy. For a viewer report, Latest uses the supplied size and sets the owner to that ID if still attached, otherwise clears it. Smallest uses the minima or falls back to the current size. Fixed uses the current size. Both preserve the prior owner. All decisions preserve the policy and viewer list. |

[Size.lean](../../../spec/V2/Size.lean) defines the [protocol rule](../../../PROTOCOL.md#size). Use the [policy proofs](Size.lean) and [resize proofs](Resize.lean) together. All selection results describe **requested** dimensions. A request is not a marker. [Discovery](../../../spec/V2/Discovery.lean) and the [policy table](../../../spec/V2/size.json) share the cases checked by `V2.Size.complete` and the names in [SessionJson](../../../spec/V2/SessionJson.lean). Compare the [exporter’s descriptions](../../../spec/Export.lean) with `State.select`, `close` and `setPolicy`; the proofs don’t check English.

| Claim | What to check |
| --- | --- |
| `Sizing.checkSize`, `checkResize`, `explicitSize` | Nonzero u16 axes. Control needs at least one axis or policy. Missing axes come from the supplied current size. Check the error code, not the erased message. |
| `Sizing.submitted`, `delayed` | Given the unique viewer lookup result, recording and queuing match `Window.submit`. The latest sender and dimensions win. Omitted cell axes and profile inherit independently. Recorded changes stick. Only an idle timer reaches the scheduling site. A wake takes the report and resets the timer. For a running session, apply that sender’s report even if the sender left. An immediate application clears the report without canceling the timer. |
| `Sizing.selection`, `setPolicy`, `close` | The viewer list and owner follow the model. Reapplying a policy clears the owner. Smallest recomputes immediately, and on close only while running. Neither operation clears a pending report. |
| `Sizing.applyReport`, `parked`, `exited` | A live report consumes pending work. After exit, return only its recorded flag without resizing. While running, forward the profile, requested dimensions and cell options. Signal a change on a pending recorded change, successful size change or owner change. Parked sessions do nothing. |
| `Resize.resizeTo`, `noProcess`, `marker`, `reportMarker`, `closeWake` | Match the executing report’s target to `resize_to` with the same observed terminal dimensions. A refused engine call and unchanged dimensions add no marker. Success on different dimensions adds one RESIZED with the selected axes at the current byte offset. Follow the [stream history bounds](Proof.lean) and allow one revision increment **at resize entry**. Profile application can already have incremented it. Under latest, closing the sender before the wake leaves no owner. `Resize.Example.afterClose` starts an empty stream and takes both the changed and unchanged paths through a queued report from a closed viewer. |

Compare [session.py](session.py) with the original methods and the generated files size.rs, resize_to.rs and resize_order.rs. In size.rs the observer supplies current dimensions and a resize result. It records the profile argument, touch and at most one resize call. The [slice model](Model/FunsExternal.lean) executes the iterator callbacks. Check the generated minimum, retain and both `any` predicates. Only the recording proof needs the lookup assumption. The pinned translator rejects the mutable lookup lifetime. The optimized extraction below handles the stateful control and timer closures. Check the link between taking the pending report and passing it to the timer decision: Aeneas rejects the mutable borrow in `live_mut().and_then`. Review the lock lifetime and change notification in the control caller. For example, switching from fixed 80×24 to smallest with one 65×30 viewer and `cols=88` requests 65×30 then 88×30 if the first resize succeeds. On refusal, the missing row still comes from 80×24. `V2.Size.twoMarkers` checks the successful case in the model.

Check [the control proof](ResizeControl.lean) against [the resize body](../../../crates/server/src/control.rs). Compare the span from `p.policy.is_some_and` through the report call with resize_order.rs. The [extractor](session.py) records policy, size read and report calls. Optimized MIR must expose both stateful calls. Check ResizeOrder/Funs.lean for both branches and the combined change flag. [TypesExternal](ResizeOrder/TypesExternal.lean) shares the extracted policy and profile types and models Option tags (None 0, Some 1). These are discriminants, not a memory layout.

- `ResizeControl.arm` joins `Sizing.submitted` to the timer branch on the same `live.timer_running`. Compare the guarded `COALESCE` declaration and `tokio::time::sleep` argument with resize_order.rs. Only a new arm records the delay. [Library](Library.lean) models `from_millis` in nanoseconds. Change just the sleep argument or just the constant, re-extract and require the proof to fail. The final `wake` takes the queued value if nothing intervenes. For a later wake, use the live state then, not the original report. The proof does not run Tokio or infer a deadline.
- `ResizeControl.tick` checks the span from `let changed = pending` through `is_some_and` in [report_viewport](../../../crates/server/src/session.rs). The timer passes the report and sender taken at wake to `apply_report`. Even after exit, the saved recorded bit can signal a change. With no report, `ResizeControl.idle` checks that the timer signals nothing. Try reversing the operands of `||`: a recorded change would skip the report. Neither theorem covers delivery.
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

### Subscription refresh

Compare [the greeting](Refresh.lean) with [WELCOME](../../../crates/server/src/connection.rs) and [subscribe](../../../crates/server/src/registry.rs). Supply the same registry, a decoded HELLO and a representable engine string. The reply and the cursor comparison use the same incarnation. A foreign cursor can exceed the latest sequence. A matching cursor requires a nonfuture sequence. Check successful replay, then remove the last successful send token: the caller must try the refused send but not install that writer.

[Watching](Refresh.lean) tracks a registered writer after a page, gap or successful replay. It checks sequence order and the journal cut, not payload identity or client application. For a general trace supply the correspondence between calls, offers and observed payloads. The examples below build traces from the calls. Use the [journal bounds](#event-replay) and the [page observations](#session-pages-and-metadata). Supply a writer token for each successful live send. At each list call use current ordered rows and the current publication cut. The cut is not a LIST field. The pages need not describe one instant. The page writer records calls, not a physical key. Supply the same connection for the trace.

- In [late](RefreshExample.lean), start with restored sessions a and c and a one-item page. Remove a after the first page. Supply all current rows. [ViewOf](RefreshRemoval.lean) checks visibility for the rows it receives, not whether any are missing. Compare the five [removal effects](PublicationRemoval.lean), the second page with c, the suppressed stale change and the next numbered event. Both orders of LIST and the event give the same page but different cuts.
- In [restart](RefreshExample.lean), the previous cursor is 92 and the new journal is empty. Inject a bell after the gap. Compare a fresh LIST with a repeated empty subscribe at sequence 1. These are alternative calls, not two clients or a second registration.
- In [offeredPage](RefreshBudget.lean), check the original payload against the sender schema even if the [reply limit](#reply-limits-and-error-destinations) selects an error. An accepted reply needs a fitting body, an open writer and a successful queue send. [offeredEvent](RefreshWriter.lean) checks one attempt for the physical key. Supply a fresh key at registration and the registry cap for the writer. The key occurs once after registration and each successful live send. Match the token to the queue and receiver observations. A refused writer still records the attempt and loses its slot. The encoder and receiver observations remain inputs. Enqueue does not prove delivery.
- [receiverAfterError](RefreshWriter.lean) chains both offers on the same queue without a drain. The writer accepts a 78-byte error, then attempts a 43-byte bell. Both outcomes charge 121 bytes. On success both frames remain pending, as in `afterSubstitution`. On refusal only the error remains pending and the writer loses its slot. Compare the bell with the Rust encoding for a at sequence 1.

Both bells are synthetic inputs to publication. The examples use a parked session a. Only a live session can [produce a bell](../../../crates/server/src/session.rs).

In a disposable copy, replace the greeting incarnation with the version, count the refused replay send as successful, use the pre-event cut for both LIST orders or require a successful receiver in the live token premise. Require each proof to fail. Run the [event tests](../../../crates/server/tests/events.rs) separately.

### Session summary order

A subscriber can see the new label in a page before the older change
gets a number. Check that the older offer then carries the new label,
including on replay. The [rule](../../../spec/V2/Summary.lean) compares
positions in one terminal's history, not timestamps or field values.
Repeats and a later edit back to the first value are both legal.

Follow one ID through a finite prefix. Use a fresh identity per screen,
no reuse in the incarnation, successful locks and allocation, and no
outside mutation or injection through the embedding API. Match actual
critical sections, not the order in which requests started.

1. [Check the producers](ExitProducers.py) from the repository root.
   Compare every `announce`, `changes`, `drain` and `publish_with` with
   its caller and the enclosing locks. Only Changed uses a queued
   position. Exited is a direct tail. A label has a direct Changed
   tail; ACK uses the queue. The close callback sends the ending,
   pending errors and the close event before any direct change. It may
   interleave with other batches but must not add summary offers to its
   own batch. The lexical checks do not prove ownership, exclude all
   indirect calls or cover arbitrary macros. For resize and the
   viewport timer, [session.py](session.py) checks the omitted lock
   and publication boundaries around the translated decisions.
   Refresh only the scratch digests, then try unlocking and relocking
   between `to_proto` and `changes`, or publishing before unlock.
   Require the corresponding boundary check to stop both edits.
2. [Check the drain](SummaryDrain.py) against [the session](../../../crates/server/src/session.rs).
   Compare the extracted loop, counters and callback with
   [capture, publishWith and label](SummaryDrainProof.lean). The adapter
   records raw events and summary calls separately. It passes the
   original ID, position and payload, not the row later selected for
   publication. Check `change().cloned()` after unlocking and before
   publication. A replaced or rejected change must not change the reply.
   Require room for all reserved positions in u64. Overflow is a failure,
   not a wraparound case.
3. [Supply the history](OrderTrace.lean) at each locked sample, including
   silent edits. Give successive captures distinct, increasing cuts even
   inside a single critical section. Cut zero is the initial sample.
   [Capture](OrderBatch.lean) matches the counter, queued changes and
   direct tail to those samples. The cut at release includes exactly
   the positions issued so far. Use a zero-summary batch for a silent
   advance. This correspondence and the absence of a second consumer
   are inputs, not conclusions about scheduling. Check the actual
   `Drain` move and handle lifetime. [The ledger](OrderLedger.lean)
   allows interleaved batches and indefinitely stalled heads, not
   reordering inside a batch.
4. Compare [order.py](order.py) and [its map model](Order/FunsExternal.lean)
   with `Slot`, `insert_entry`, `publish_summary` and
   [retire](../../../crates/server/src/registry/runner.rs). Aeneas cannot
   translate the mutable borrow through `and_then` and `filter` here.
   Check the replacement branches and writeback at the same ID. Model
   `Arc::ptr_eq` by equality of handle numbers, the completion watch by
   its sampled value and the held state lock by exclusive access. Check
   that nothing intervenes between selection and the one recorded call
   to `publish`. Birth inserts and numbers Created under that lock;
   restore and pipe-only commands do not publish a birth. A stale
   Changed gets no number. A missing exit handle is a failure, not
   another suppression path.
5. Check [the slot proof](OrderSlot.lean) and [its use](OrderState.lean).
   The number consumed need not be the highest position seen. Clearing
   a floor at equality is safe because distinct consumed positions
   in that prefix exhaust it. If a position stalls, the floor can
   remain. A later page at the same high position still replaces the
   row: output may have advanced without another Changed.
6. [pages.py](pages.py) produces both the handle-only page and a mutable
   visit. Direct translation of the mutable range fails on the borrow
   and loop exits. Check both stops in `visit.rs`, the slot projection,
   codec and backward writes in [the visit model](Visit/FunsExternal.lean).
   [returned](PagesVisit.lean) lifts the one-entry visit over a sorted,
   ID-matched table. Check the unchanged suffix and skipped commands,
   not just the returned rows. Only included rows call `observe`.
   [page](OrderConnection.lean) threads the new slot into subsequent
   steps. Use the [page bounds](#session-pages-and-metadata) and the
   actual counter and session from the same lock. Each terminal is
   sampled separately. A refused reply can still advance a floor.
7. [Run](OrderRun.lean) checks the translated calls on one slot.
   Match the [journal operations](SummaryJoin.lean) to the same
   ID, maps, page rows, offer cuts and selected payloads. `Pairs` is
   this matching premise, not a proof that independent runs agree.
   [reader](OrderConnection.lean) derives the row order; it does not
   take ordered observations as input. For exit also supply the raw
   [gate schedule](ExitSchedule.lean). Match each stopped-state
   observation to the same session and [post-exit steps](ExitSeal.lean).
   [ExitSeal.py](ExitSeal.py) tracks only ID, status, exit, timestamp,
   policy and cursor. Inspect the explicit branches for `is_some_and`,
   the viewer, record and timer stand-ins, and the stream-changing
   operations that must be unreachable after exit. Check completion
   after PTY draining and no second end. [ExitChoice](ExitChoice.lean)
   rechecks the selected exit and removal order. A queued change can
   show exited status before the final marker. It need not have the
   final cursor.
8. [Follow a writer](SummaryQueue.lean) from a successful first
   subscription decision. Keep the [journal bounds](#event-replay),
   one encoder, one physical key per connection and one queue for
   replies, replay and live offers. Match writer tokens and admission
   to the same `Traffic` run. Check `fifoLabels` and `reading`: a
   prefix of written items admits a corresponding prefix of accepted
   packets. Labels identify calls, not unique byte strings. Supply
   faithful packet decoding and the prefix the reader processed.
   Resume from the last applied event in the same incarnation before
   requesting new pages. LIST does not move that cursor. Earlier
   replay, independent replies, ATTACHED, raw transition history,
   client reconciliation across a gap and eventual delivery are outside
   the claim.

Check [overtaken](OrderExample.lean) with a delayed exit batch, a later
label, retirement and a stale change. Compare both payload sequences.
In [joined](SummaryExample.lean), key 7 reads only the page. A later
LIST to 8 fails, 7 gets a repeat page, then refuses a synthetic bell.
Key 9 resumes at zero. Check that it receives the newer label again,
not the original change. The parked session is a page fixture, not a
bell producer. The example supplies small encoded frames.

Challenge one result at a time in fresh scratch directories. Check
source guards first. Where a reviewed digest changes, update only the
scratch input pin. Retranslate and rebuild the affected modules with
warnings fatal. A source stop, failed translation or stale import is
not a failed theorem. Also mutate the adapter and the external model
separately. Restore and rerun the positive checks.

| Edit | Check |
| --- | --- |
| Skip the direct position, count a bell or run the callback after the tail | `SummaryDrain.capture`, `publishWith` |
| Return no direct change from `change` | `SummaryDrain.change`, `label` |
| Stop refreshing an existing floor or change the selection comparison to strict | `OrderSlot.page`, `substitute` |
| Keep a consumed head or reuse the last issued position | `OrderLedger.pop`, `grant` |
| Compare a handle to itself in the adapter or discard map writeback in the model | `OrderMap.reject`, `upsert` |
| Move observation before the byte test or drop it from the visit model | `Pages.Visit.step` |
| Release the gate before publishing or remove the stopped-session check during resize | `Publication.critical`, `ExitSeal.frame` |
| Forget a repeated page, shift replay or pair an offer with the original payload | `SummaryQueue` and `Pairs.rows` |

### Subscription clients

The [CLI](../../../crates/clankermux/src/main.rs) prints the page results, then events. It does not apply the events to the list. The [worker](../../../web/packages/clankermux/src/client/worker.ts) updates a map and remembers a cursor. Do not use the worker model as a proof of the CLI or vice versa.

- Compare [consumer.py](consumer.py) and consumer.rs with the Events flags, dispatch, events, all_sessions and following_pages before updating the digest of the entire CLI main.rs, including tests. The adapter projects Connection to the WELCOME incarnation. It omits printing and returns the arguments at each async call. In Consumer/Funs.lean check both closures, the gap comparison, both defaults and the vector extension. Translating unwrap_or_else with `--include core::option::_::unwrap_or_else` fails on the unit constant. [Library](Library.lean) calls the closure only on None and models string clone and option equality. Check the [session alias](Consumer/TypesExternal.lean) and [extend alias](Consumer/FunsExternal.lean). [Life](Life/FunsExternal.lean) assumes successful ordered concatenation for a vector argument.
- [ConsumerProof.dispatch](ConsumerProof.lean) pairs `--after` with the supplied incarnation or the new WELCOME by default. Without an offset the request has neither field. Supply a fresh connection, the same epoch and the [journal bounds](#event-replay). For a reply rather than rejection, compare the CLI branch with that typed reply. A gap alone starts LIST with no key. A supplied page takes precedence. Check `fields`, `rawStart` and `rawAppend` against the original named fields and whole sessions. [follow](ConsumerProof.lean) joins [page selection](#session-pages-and-metadata) to one CLI append. The combined count must fit usize. Assume successful allocation. These joins require matching typed values across the wire. They do not prove transport, Serde, the async loop, printing, event buffering or cancellation.
- [watching](ConsumerProof.lean) passes the server’s [Ordered](../../../spec/V2/Refresh.lean) trace to [scanned](../../../spec/V2/RefreshTrace.lean) **if** the current, unscoped worker receives and processes it in that order. Match each positive-count page to ordered rows whose terminal IDs agree with membership after the applied events. During paging the map contains no spurious keys and covers all keys through the last page cursor. Completion gives membership, not simultaneous field values. In [removed](ConsumerExample.lean), the pages contain a and c, but removal at 1 leaves just c in the worker. A delayed removal can violate the membership premise at a page cut.
- A gap resets the view and cursor. A no-gap reconnect during paging restarts LIST but keeps the applied cursor. With a complete view it preserves both. [afterDelay](../../../spec/V2/RefreshReplay.lean) takes a prefix of retained replay in the same incarnation, then checks a fresh subscription after more publications. It compares event lists on resumption and detects retention loss. Later and live events are inputs. This is a model law, not a TypeScript, scheduling or delivery proof. Require exact integers. JavaScript numbers can round sequence 9007199254740993 to 9007199254740992.

In disposable copies drop the explicit incarnation, invert the gap test, lose a continuation or clear accumulated rows. Check the digest first, then review and refresh only the scratch digest and re-extract. Require the corresponding proof to fail. Swap oldest and latest only in `received` and check `fields`. Run [the CLI replay test](../../../crates/clankermux/tests/cli.rs) and [worker reconnect tests](../../../web/packages/clankermux/test/client/worker.test.ts) separately.

### Reply limits and error destinations

The limit applies to the JSON body. Unless the writer is already closing, a normal offer charges the selected frame, including its header, not the rejected reply. [Budget.Example.substitution](BudgetExample.lean) sets a synthetic limit of 54 bytes. A 55-byte subscription reply selects a 68-byte `limit_exceeded` error. The replacement message makes the body **75** bytes. Rust does not recheck that last frame. The queue accepts 85 bytes and the subscriber is installed. This is a proof input, not a supported CLI setting or an end-to-end handshake. The catalog advertises only `invalid_request` for `subscribe`; the writer can still replace an oversized reply after dispatch.

[Budget.Example.stillSubscribed](BudgetLate.lean) uses a 1024-byte cap and a parked session with a 900-byte argument. The 1184-byte reply becomes a 68-byte error. The writer charges 78 bytes. With one successful send available, the next fan-out still sends to that subscriber and keeps it. The event bytes and acceptance are inputs, not proof of delivery.

[Budget.Example.refusal](BudgetExample.lean) uses the default frame limit. A request for events after 42 with latest 0 and the current incarnation keeps the signed ID −7. The receiver refuses the 84-byte error body and its header. The writer still charges 94 bytes, with nothing pending and no new subscription. Compare the compact JSON from `substitution` and `refusal` with [typed Rust frames](verify-wire.rs) in [the discovery check](DiscoveryExamples.lean).

Compare [budget.py](budget.py) and gate.rs with [connection.rs](../../../crates/server/src/connection.rs). The [connection guard](gate.py) covers the writer methods and `Connection::fatal`. The adapter returns the arguments of the selected encode call and distinguishes `send_last` from `send`. Check Gate/Funs.lean for header subtraction, both comparisons, request ID, channel, code and replacement message. Compare `reply` and `reply_raw`: the latter supplies the raw UTF-8 length and a target-width flag. On 64-bit targets the addition of the header and 37 must fit usize. Each encoder’s observed slice travels with its arguments into `send_reply`. The [JSON encoders](../../../crates/proto/src/frame.rs) are source-guarded, not translated here: check delegation with 128, serialization, the actual length and header backfill. Check the literal and formatted diagnostics in [event replay](#event-replay) separately.

| Claim | Check |
| --- | --- |
| [Budget.routes, Budget.reports](Budget.lean) | Fatal errors use the final send on channel zero with no ID. Request errors keep the ID on channel zero. Attachment errors keep the channel and omit the ID. A reply at the limit fits. |
| [Budget.rawReply](Budget.lean), [Budget.Example.rawBoundary](DispatchRaw.lean) | For the same value and encoded observations, both paths give the same writer decision. A restored read with 62 raw bytes reserves 128, fits an 80-byte payload limit exactly and selects an error at 79. This checks the hint, not allocation. |
| [Budget.rejected](BudgetTraffic.lean) | Invalid subscriptions preserve the prior flag and subscribers. The writer selects the exact diagnostic or fallback and attempts the same queue operation as for a reply. |
| [Budget.subscription](BudgetTraffic.lean) | The translated page loop and journal supply the sessions and publication cut. The result matches the discovery schema exactly when each session does. Only a first call adds a subscriber. Match the actual send, writer key, queue count and selected bytes to one step of the [writer history](#writer-pressure-and-delivery). Neither substitution nor enqueue refusal undoes registration. |

Supply valid ordered session rows, compact session lengths, journal bounds, physical writer identity, queue state and receiver result. Use compact UTF-8 JSON in field order, a body length representable by u32, and frames and queue arithmetic that fit usize. The proof of frame selection uses the observed lengths. The page and rejection proofs require the complete observed frames, including the header and the unchecked fallback if reached. It does not prove Serde, arbitrary oversized values, a simultaneous session snapshot, locking, or that a peer reads a frame.

In a disposable copy, change `>` to `>=` in `Writer::send_reply`. Expect the connection guard to stop extraction. After reviewing the changed digest in that copy, re-extract Gate and expect `Budget.reply` to fail at equality. Separately, change the raw ID or channel and require `Budget.rawReply` to fail. Using capacity for length must stop extraction or translation. Check that the native frame comparison fails too for a capacity-based limit. Restore the source and guards. Run the [limits tests](../../../crates/server/tests/limits.rs) and [event tests](../../../crates/server/tests/events.rs) separately.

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

The pinned Aeneas rejects the recursive Serde traits. The adapter substitutes typed frame descriptions for encoder results. It preserves the tag separately from the body and keeps both byte slices. Run [the attachment checks](../verify-clankermux/features/attachments.md) for serialization, coalescing and delivery.

### A batch of turns

[BatchRun](Batch.lean) connects calls to the translated turn on one fixed stream. [Backedge](Backedge.lean) compares that relation with a separate translation of the whole frame loop. A continuation carries the task, vector, marker iterator and budget, including a last turn at zero budget to drain ties.

The unmodified loop hits unsupported nested borrows. [turn.py](turn.py) lifts just the peek and offset choice into `batch_next` and the borrowed read and unwrap into `batch_read`. Both helpers are translated. Compare generated lifted.rs with [attach.rs](../../../crates/server/src/attach.rs), including the break and cursor updates. The name `source` avoids shadowing the generated Lean namespace `stream`. In Model/Funs.lean check both closures, the two slices, `Task.drive_loop.body` and the arguments to `Task.drive` from `Task.fresh`. The iterator contract preserves the logical suffix, not its peek cache. Neither the borrow lifetimes nor equivalence of the two Rust source forms are proved.

Let D be the smaller of the remaining bytes and the remaining budget. Start with a retained, aligned cursor and a payload limit above eight. Both the total byte count and the starting offset plus the entire remaining budget must fit u64. The prefix length plus the number of unseen markers plus D must be strictly below usize::MAX. These bounds leave room for one output per byte and the final marker drain.

| Audited claim | What it checks |
| --- | --- |
| `replayBatch` | A run stops within D+1 turns. It consumes exactly D bytes and all unseen markers through the resulting offset, including ties. The marker suffix, cursor, budget, channel, frame limit and prior frames all agree with that result. |
| `Backedge.unroll`, `runs`, `exactRun` | Unroll the translated loop by one turn, including setup errors. From arbitrary state, success with a given result is equivalent to a finite run. Each continuing turn grows the frame vector, even if the cursor does not move. |
| `Backedge.fresh`, `fromStart` | On the path past the gap and wait checks, start with an empty vector, the actual marker suffix, the coalescing peek and the 65,536-byte budget. Match the returned task, frames and remaining budget in both directions. |
| `Backedge.replay`, `serves` | Under the replay bounds the loop succeeds. From a genuine cursor accepted for resume, the frames project to [Serves](../../../spec/V2/Stream.lean) for the same interval and channel. |
| `Backedge.badCap`, `exactFailure`, `failureFromStart` | Checked subtraction below eight fails after reading the end. Loop failure is equivalent to a finite prefix of continuing turns followed by a turn with that error. The same holds from setup when the marker query succeeds. This does not predict release overflow behavior, unwinding or allocation failure. |
| `batchUnique` | Any two runs from the same inputs stop in the same number of turns with identical results. |
| `FrameExample.batchWitness` | The same history yields a complete batch, a stop on a resize, and just the second resize with zero budget at a partially seen tie. |

Challenge the two lifts separately. In scratch, change the peeked offset or shorten the slice limit. Require each extraction guard to reject the change. Then accept that edit in the scratch adapter only. Separately, insert a break immediately after advancing to zero remaining budget. For each mutation regenerate with turn.py but restore the original turn.rs before extracting Model. This freezes the one-turn reference. Require the reference proofs to pass and Backedge to fail.

Compare original and lifted Rust with a wrapped ring, a resize at the budget boundary and an exit at the same offset. Check both slice ranges, frame payloads, marker suffix, budget and cursor. At a payload limit of eight, check only a single turn: with pending data and positive budget it can append an empty output without advancing.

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

### Resuming one attachment

An OPEN request alone cannot reset finality. [The instance model](../../../spec/V2/Instances.lean) starts a segment at a successful installation. Supply the server and connection epoch. The channel and reservation number come from the accepted OPEN. An error, a GAP, another ATTACHED or traffic on a different slot cannot reopen an exited stream. A new installation can, even if the public ID has wrapped.

[Slots.install](ChannelInstall.lean) keeps the effective request, resume candidate and activation task from the same call that produced the handle. [The later check](Continuation.lean) needs a valid view of the same live session and the intervening writes. If bootstrap chooses a snapshot, the resume attempt leaves the task alone. Otherwise the packet advertises the selected byte and marker and no snapshot length. The returned cursor and channel, with the negotiated frame cap, start replay.

Use the [batch bounds and source premise](#exit-across-batches). [The comparison](InstanceProof.lean) places every new descriptor in order. It also permits a supplied interleaving with observations ignored by this slot, and checks every prefix, including part of a batch. It does not establish epoch identity, scheduling or delivery.

[The example](LiveTrace.lean) uses a supplied typed OPEN on a default control connection and a synthetic stream with room for two bytes and two markers. Write A, resize to 90 by 24 at byte 1, write B, then resume on channel 7 at (1,0). ATTACHED advertises that cursor and the current 90 by 24 screen. A subsequent exit with code 7 leaves the replay with the resize, B and exit. Starting the same replay at (1,1) skips only the resize. Change the expected cursor, the retained resize or the slot in a scratch copy and require a mismatch.

### First invalid event

[The comparison](../../../spec/V2/FirstBad.lean) checks the exporter's loop against a separate scan per connection and channel. It counts every event, including disconnects. Empty batches add nothing. For typed slots, supply one server epoch, channels below 2³² and any issuance numbers for successful opens. The comparison forgets issuance, not phase. Take each prefix before dropping ignored events.

[The replay proof](TraceCheck.lean) gives a sufficient condition for acceptance: for each slot, supply an ignored prefix, then zero or more installations and their ordered replay descriptors. Use the [same replay bounds](#exit-across-batches) on each segment. This does not identify actual installations, parse client traces or validate payloads. A fragment can pass without an OPEN.

[The installed example](LiveTrace.lean) supplies a nonempty replay on connection 2, channel 7. Match its resize, output and exit to the trace across batch boundaries. A rejected request on connection 3 and a GAP on channel 9 leave the replay alone. The proof checks every slot before applying `exported`. It compares descriptor kinds and slots, not how event payloads are decoded.

In a scratch copy, let a successful OPEN on the same channel of a different connection reset the slot. Require `V2.Instances.foreignInstall` to fail. Restore the check, then make the exporter return `i + 1` instead of `i` on rejection. Require the one-step comparison `next` to fail. Both checks run before the export and [the replay example](InstanceProof.lean).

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

### Withdrawing a viewer

[Task::run](../../../crates/server/src/attach.rs) removes by attachment ID, not frame channel. [The adapter](Activation.py) uses the same pre-close page twice: once for sizing and once for the fields retained on the page. Check both against [the rule](../../../spec/V2/Withdrawal.lean). It removes every match and clears a matching owner. The translated store records the attempted Release of `ended`, not visibility. Compare the order of the locked operations, event flush and park spawn against the guarded source. The proof does not run the coroutine.

- [Withdrawal.withdraw](Withdrawal.lean) compares the proposed resize, not a guarantee that resizing succeeds. [Withdrawal.resized](CloseEvents.lean) connects a requested size to the translated resize, revision and marker history. Supply the same live stream and shape, the engine result, counter and marker room, then a valid post-resize page matching the result. [The two-viewer example](WithdrawalExample.lean) leaves one 99 by 42 viewer and a marker at byte zero. Without a target, `settled` uses the retained page directly.
- `received` takes the first ending, remaining mailbox and the events supplied to the flush. Match the resulting summary and event sequence. Only a winning Removed suppresses the extra session change. This does not verify where the supplied events came from, journal insertion, delivery or how the winner was chosen.
- [Withdrawal.handoff](LastViewer.lean) tests for a running session with no remaining viewers. The later forced request checks stopping, not the audience again. Supply the same ID and held instance, not the same schedule. Use the [save assumptions](#save-timing-and-metadata) even if a viewer has since joined.
- [Withdrawal.removedSave](Retirement.lean) matches removal attempts and the hidden slot to a full save with a [retired recheck](../../../spec/V2/CloseSave.lean). Require the same key, handle, terminal after marking, save start and allocated generation. The example starts at tick 10 with counter 11. After capture, [the save](../../../crates/server/src/registry.rs) locks the session again to allocate generation 12, then releases the lock before writing. The write and the removal observation both use 12, not 13. The save rechecks the session after the write and attempts keyed cleanup if it is gone, whether the write succeeded or failed. A skipped capture has no such cleanup. Neither concurrent ordering nor deletion on disk follows. `stopping` checks the shutdown notice and a separate sweep against supplied viewers.

Test source drift and proof failures separately. In a disposable copy of attach.rs change the withdrawal summary to `s.to_proto(true)`. Run [SnapshotCapture.py](SnapshotCapture.py) and [Activation.py](Activation.py) separately on the copied sources in the runner’s scratch directory. Require the first to reject the digest and the second to reject the withdrawal sequence.

In separate disposable runs edit generated activation.rs just before `extract Model` in [check.sh](check.sh). Use Relaxed instead of Release in `withdraw`, invert the matching owner test in `fields`, or use `to_proto(true)` in `summary`. Re-extract and require `Withdrawal.withdraw`, `Withdrawal.rows` or `Withdrawal.announcement` to fail, respectively. Also change the removal handle and generation in the example separately.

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

### Native attachment queue

Does a full queue hide the original CLOSED frame from the overflow handler? A [sender](../../../crates/client/src/queue.rs) that sees a closed receiver rejects without an offer. Otherwise it tries to reserve the frame charge. Insufficient space returns the original frame. A receiver can also disappear after reservation: the post is attempted but the caller sees Closed.

- Compare [the extraction](inbox.py) and inbox.rs with `Sender::send` and `end`. It records the destination and value of each post. Use Frame for incoming and Vec<u8> for outgoing frames. [InboxProof.layout](InboxProof.lean) uses InboxWidth/Funs.lean to check the [attachment limit](../../../crates/client/src/connection.rs) and the pinned target’s 56-byte Queued overhead, not the 40-byte held Frame. [The model](../../../spec/V2/Inbox.lean) adds the header and payload. Check both the usize addition and the u32 conversion.
- [Supply](Inbox/TypesExternal.lean) the sender key, closed bit, available permits (none for a closed semaphore) and post result indexed by value and permit. [The adapter](Inbox/FunsExternal.lean) logs attempts, including refusals. `InboxProof.closedRoute` feeds the actual result into [CLOSED dispatch](#native-closed-under-pressure) and checks the uncharged tail post. `InboxProof.nonterminal` checks earlier OUTPUT loss: try the loss frame, attempt CLOSE and leave the channel Closing. A subsequent CLOSED of any payload length removes that entry without a second tail. If queuing CLOSE failed, that later step is conditional, not a reachability claim.
- Compare `Pressure.recovery` with [the OUTPUT refusal rule](../../../spec/V2/Inbox.lean) for both a full queue and a closed receiver. Only Full posts a tail. [The route observer](observe_route.rs) allows one CLOSE attempt per trace and rejects a second even if both are identical. Duplicate the send in a disposable connection.rs, regenerate with route.py and check that `Pressure.refused` fails. The same change should fail `attachment_overflow_signals_loss_without_blocking_other_routes` with the real queue.
- These observations do not establish Tokio’s available permits, lifetime of a queued permit, receipt, FIFO or CLI behavior. In a disposable inbox.rs drop the acquired permit, change the charge to zero or turn Full into Closed. Re-extract and require the proof to fail. Run `cargo test --locked -p client budgets_include_in_flight_values_and_empty_items` against the real queue.

### Terminal attachment responses

Does a detached notice stop the CLI or make it reopen? [ClientReply.recovered](ClientLoss.lean) derives the exact action and stop decision if the consumer handles the attempted detached tail from [a full native queue](#native-attachment-queue). For an earlier lost OUTPUT, `lostEarlier` instead applies the loss frame, chooses a fresh OPEN and checks why a later CLOSED gets no second tail.

- Compare [the extraction](client_step.py) with [Attachment::handle and deliver](../../../crates/client/src/attachment.rs) and [Shell::apply, write_out and the frame loop](../../../crates/clankermux/src/attach.rs). Inspect client_step.rs after [accept.py](accept.py) generates client.rs. The handle and CLI proofs here cover GAP, CLOSED and ERROR. The extraction also translates login, bootstrap, held frames, stream updates, event and wire widths, weak sends and send_frame. Translation alone does not verify these paths. Aeneas cannot translate Option::as_mut directly. Check [the shared model](Library.lean) and how the returned terminal is written back.
- Supply [parse results](ClientStep/TypesExternal.lean) indexed by payload. Errors include the rendered protocol diagnostic. [The observer](ClientStep/FunsExternal.lean) records each action with its terminal and session, returning the same terminal. The selected CLI arms do not modify it. [ClientReply.observed](ClientReply.lean) compares the terminal in the callback with the display after the notice. `ClientReply.discarded` checks that GAP returns to Opening and exposes no terminal. The bootstrap decoder supplies the current terminal and the separate transfer result on end.
- [ClientReply.applied](ClientReply.lean) compares all 17 error codes with [the response rule](../../../spec/V2/ClientReply.lean). A refused action keeps the attachment and attempts BEL then flush, even if writing failed. Inspect both supplied results in the log. A fatal error retains its original typed argument, not the formatted display string. A success without a stop also honors a preexisting reopen request. `malformed` checks the protocol error with no callback.
- Supply a parse only for the relevant tail: the canonical detached notice with the allowed message, or the loss frame. `ClientReply.Example.responses` uses byte-indexed replies for a detached notice and loss of a nine-byte OUTPUT. The join evaluates the attempted frame; it does not prove receipt, Serde, terminal transfer, OS writes, diagnosis formatting or reconnect progress. Challenge the proof in a disposable client_step.rs by hiding the terminal, dropping the session, flipping the retry condition or skipping the flush. Re-extract and require each to fail.

### Applying a native stream frame

A failed terminal resize consumes the marker and keeps the engine state returned on failure. It does not call the action handler. Compare [the rule](../../../spec/V2/Receive.lean) with [the stream method](../../../crates/client/src/attachment.rs), [the raw postconditions](Receive.lean) and [the cursor, operation log and callbacks](ClientTurn.lean).

- [client_step.py](client_step.py) extracts `stream` and `check_marker` alongside dispatch. [ClientStep](ClientStep/FunsExternal.lean) calls the translated binary parser and supplies typed RESIZED and EXITED by payload. It records writes and four resize arguments against the borrowed terminal. Check both ordinary and mutable uses of `ok_or_else` and `branch` in the generated code. Only a terminal loan needs a writeback function. The observer records action, terminal and session without changing them.
- [NativeReceive.outputTurn](ClientTurn.lean) starts at [V2.parseOutput](../../../spec/V2/Output.lean), including offset-only input. The sender's [track](../../../spec/V2/Stream.lean) requires a nonempty body. Test a short prefix separately. Supply room for u64 arithmetic. RESIZED and EXITED joins start in streaming state. The raw method also handles a resize with no terminal, not a claim that dispatch reaches it.
- The terminal supplies a new value on every call, including resize errors. This checks effects requested, not Ghostty state, callback mutation by other clients or rendering. Desync formatting and engine error text are erased. See [held replay](#applying-held-frames) for the evolving state.
- In a disposable projection, swap axes, set a cell argument, drop a write or return before delivering the output. Re-extract. Reverse the loan writeback in the adapter alone. Require the affected theorem to reject each change.

### Native screen timing

The [protocol](../../../PROTOCOL.md#bootstrap-from-a-snapshot) tells clients to wait for
SNAPSHOT_READY. The native receiver calls the screen handler on the
SNAPSHOT that completes READY. Do **not** wait for a second display
callback on the empty signal. Compare [both rules](../../../spec/V2/Screen.lean)
and [the two-frame witness](Screen.lean). That witness concerns action
delivery, not whether a display painted.

- [The handler](client_step.py) adds a reader argument for observations
  at the [native decoder](../../../crates/ghostty-vt/src/snapshot.rs).
  Before the first decode, supply the buffered bytes. Allow room for
  the appended payload and a u32 length. `Screen.found` uses the translated
  READY scanner and [SnapshotTransferProof.ready](SnapshotTransferProof.lean).
  The 19+1 model example checks a record boundary, not a valid terminal image.
- Compare the [requests](ClientStep/FunsExternal.lean) with decoder
  `push`, `ready_available`, `ready` and `drain_pages`. Supply the
  post-call decoder and result, even on failure. `ready` does not
  return its unused loan to the observer. After decode, the reader's
  bytes index requests, not the decoder's compacted buffer.
- Check the exact action, terminal and session. Supply read-only
  callbacks. `Screen.early` assumes successful decoding with a terminal.
  `Screen.hidden` and `Screen.history` also cover decoder errors.
  The proof does not check the decoder's FFI, page loading or web timing.

### Applying held frames

[NativeReceive.delivered](HeldBridge.lean) starts with an empty bootstrap
buffer. A marker can begin a held sequence. Supply only stream frames
and keep the total payloads plus 40 bytes per frame within 4 MiB.
[Bootstrap.accumulate](Bootstrap.lean) proves that only the held sequence
and its exact charge change. [The second extraction](client_step.py)
uses those same frames, cursor, session and decoder. It names the status
projection and wraps the transferred terminal in `Owned` to distinguish
it from a mutable loan at `?`.

- Give terminal presence, a successful page drain, FINISH and the transferred
  terminal as observed at snapshot end. Use the same payload-indexed
  marker decoder and read-only callback as for [one frame](#applying-a-native-stream-frame).
  Bound the initial marker plus frame count and every parsed output end
  by u64.
- [DrainHeld](DrainHeld.lean) checks each dispatch.
  [HeldRun](HeldRun.lean) follows the recursive receiver through the
  actual stream calls, including the first error. Later frames do not
  run. The [replay rule](../../../spec/V2/Replay.lean) checks cursor,
  terminal retention, operation requests, callback order and the
  first failure. A resize failure consumes its marker. Another stream
  frame after EXITED fails before stream dispatch. The trace pads
  unattempted entries for the fold; these are not observations.
- `NativeReceive.aligned` compares successful runs to `track`.
  `NativeReceive.accepted` also gives success for a matching sequence of
  decoded frames with successful resizes and no frame after exit.
  `V2.Client.playable` relates that last condition to stream finality.
- [Interleave](Interleave.lean) checks immediate OUTPUT at 100, a held
  resize and OUTPUT, the final SNAPSHOT and then SNAPSHOT_END. Supply
  the decoder result after the chunk. The example transfers the same
  terminal, including the first write. Reproduce the 26-byte suffix by
  resizing a 10×3 terminal to 20×5 and back, writing 100 carriage
  returns and splitting the encoded snapshot at READY. Check the next
  offer at (102, 3). Before the first marker, try a short OUTPUT or a
  wrong offset. Check that only the latter starts fresh.
  Append a wrong offset and another output. Only the first two held
  actions fire and [the CLI decision](Reopen.lean) starts fresh.
  A resize error consumes the marker and stops the CLI instead.
- In a disposable copy, lose the queue during the history drain, turn
  a held Desync into Protocol or skip resetting on Desync. Re-extract.
  Check `Screen.history`, `NativeReceive.sequence` and `Handshake.recovery`
  respectively. If changing the recursive call, adapt just the call
  rewrite in [client_step.py](client_step.py) to retain the changed error.
- The callback records its arguments without changing the terminal.
  [CLI paint](../../../crates/clankermux/src/attach.rs) can change
  passthrough. Supply the shell and outcome at the error boundary.
  Rendering, decoder internals, VT contents and delivery remain outside
  this check.

### Native requests and OPEN registration

A native REQUEST can fail without offering a frame to the writer. A
native OPEN does not use the same size preflight. The server's
[connection rules](../../../PROTOCOL.md#framing) apply to both.

- Compare [send and send_json](../../../crates/client/src/connection.rs)
  with [the extraction](departure.py) and [Outgoing](Outgoing.lean).
  Supply serialization by typed body, including physical parameter
  identity. The REQUEST limit counts serialized payload bytes, not the
  header. Check equality, one over, a smaller frame cap and the u32
  ceiling. An already observed connection error wins over a local size
  diagnostic. Formatting is represented by its arguments.
- `Outgoing.sent` uses [Writer.plain](Writer.lean). Allow usize room
  for header plus admitted bytes. The same bound applies to
  `Outgoing.submit` and `OutboxProof.checked`. The UTF-8 method name
  in `Outgoing.method` must fit in u32. For channel zero the model parses
  the packed frame and selects REQUEST on an established server with
  those limits. This does not check the JSON inside it.
- [Begin](Begin.lean) records each call's ordered steps. Supply the
  allocated id, distinct endpoint identities, the state observed under
  the lock and the result of each `send_frame` call. Check the REQUEST
  id and parameters passed to serialization. Compare `pendingTrace`
  with the observed log: no insertion if already stopped, insertion
  before serialization otherwise, and a removal attempt on local
  failure. For OPEN check queue creation, occupied channels,
  registration before the offer and return of the paired receiver.
  [The stopped OPEN example](OutboxProof.lean) checks a free channel
  after the connection ended. The client returns the same error
  without looking up or registering the channel.
- [The observer](Departure/FunsExternal.lean) uses exclusive access
  only to log these calls. It does not implement atomics, uniqueness,
  maps, locking, the non-REQUEST JSON encoder, writer behavior or
  delivery. An insert or remove request says nothing about the contents
  of a shared table after unlocking.

### CLOSE after native attachment loss

An OUTPUT refusal changes the route to Closing before the client
tries to enqueue CLOSE. A closed inbox gets no extra terminal post.
A full inbox gets one uncharged loss-frame attempt.

- [Check the argument log](observe_route.rs) against the actual
  [branch](../../../crates/client/src/connection.rs). It records the
  frame kind, channel, payload length and queue byte count. Only an
  empty body is determined by its length here.
- [WeakProof.close](WeakProof.lean) links that call to the translated
  encoder and the [weak sender](../../../crates/client/src/queue.rs).
  The refused OUTPUT payload plus its 10-byte header must fit in usize.
  Check the 10-byte CLOSE frame and 50-byte charge. Supply the result of
  upgrading the weak handle, keeping its endpoint and semaphore
  identity. [The adapter](Inbox/FunsExternal.lean) specializes
  `ok_or` to the queued type. The generic sender then handles
  reservation and posting as for the [outbox](#native-outgoing-queue).
- Check failed upgrade, closed receiver, full queue and refused
  post. Each makes the route return Desync. A successful offer
  does not mean the writer sent CLOSE or the peer acted on it.

### Native HELLO and first frame

[Extract](greeting.py) the HELLO builder, write and flush sequence,
decoder poll and read branch of [handshake](../../../crates/client/src/connection.rs).
Supply the package version for the build variable. The app name, version
and any present engine must each fit `u32::MAX` UTF-8 bytes. `None`
needs no engine bound. Check [the encoder inputs](GreetingProof.lean):
HELLO, channel zero, version 2, the supplied peer and engine, and no
capabilities. Supply the encoded bytes and completed I/O results.
A failed write returns its local error without flushing.

- [Poll the decoder](Decode.lean) at the default 1 MiB frame limit.
  Give `usize` room for the ten-byte header and declared frame from
  the cursor. For an incomplete frame, supply a completed read with
  count within the buffer and room to append it. Zero means Closed.
  A positive count extends the unread bytes by exactly that prefix,
  not by the whole 64 KiB buffer. The cursor stays at zero after
  compaction and refill, ready for another poll.
- For a complete frame, [supply the typed JSON result](Greeting/FunsExternal.lean)
  by payload. Only a successfully decoded ERROR is a server refusal.
  Bad payloads, decoder errors and unexpected tags are local failures.
  Check the diagnostic inputs, not their rendering.
- Check the exact unread suffix and pass the same WELCOME value to
  [the attachment](Handshake.lean). The server must send WELCOME on
  [channel zero](../../../PROTOCOL.md#framing) with [version 2](../../../PROTOCOL.md#handshake).
  `V2.Client.Greeting.notChecked` shows the native client accepts a
  decoded WELCOME even on a nonzero channel or with another version.
  The protocol does not require the client to reject either case.

Changes to the split, task handoff or `Frame::json` stop extraction
for review. This guard proves neither task startup nor JSON parsing.
[The native cursor check](accept.py) also stops for review on any
change to `connection.rs`, even outside these projections.
Serialization, allocation, socket effects and peer receipt remain open.

### Native reader and writer

[Extract one turn](pump.py) of [read_loop or write_loop](../../../crates/client/src/connection.rs).
Supply which arm won each `select!`: stop or read, stop or dequeue,
then stop or send for a dequeued item. A change to any of the three
selections stops extraction for review. The proof does not choose a
winner, cover simultaneous readiness or prove biased polling order.

- [Read](PumpProof.lean) the stop observation before polling the
  decoder. Supply the negotiated frame limit. Record the exact header
  and payload of a buffered frame and supply the route outcome by
  frame. For a pending poll, supply the selected read as above.
  A zero count is Closed, not a protocol error.
- `PumpProof.pressure` uses the channel-zero router result for an
  EVENT whose charge exceeds the open listener's remaining permits.
  Supply the permit count, decoded event and room for header plus
  payload. Desync leaves the listener present at router return.
  Supply the table under the next lock: another call may have
  replaced the listener or ended the connection. For a first winner
  supply a [bounded loss-frame encoding](#native-route-cancellation).
- [Write](Pump/FunsExternal.lean) from the dequeued bytes, not from
  a successful enqueue. Client policy: a selected send flushes only
  after a successful write. Neither stop selection nor queue closure
  records a completed flush. Queue closure and completed I/O failures
  yield terminal reasons. Check the exit code separately: it calls
  `end_routes` before shutdown and ignores shutdown's result.

The log covers completed branches only. A losing future could have
written a prefix or begun flushing. Scheduling, queue delivery, permit
lifetime, lock identity and transport effects remain open.

### Native channel zero

[Read route and events](../../../crates/client/src/connection.rs)
alongside [the extraction](arrival.py). Start after locking the table.
Check channel zero only. The other branch belongs to the
[attachment queue](#native-attachment-queue). An ended connection
ignores the frame. Supply each JSON result by type and original frame.
Value and decode error keys stand for the entire result or diagnostic.

- Follow [reply and error](ArrivalProof.lean) through the pending
  table. Give each request id at most one entry. The callback receives
  the result or the full numbered error. Check the id, physical endpoint
  and attempted send even if nobody receives it. An unknown or repeated
  id produces no callback. [Errors](../../../PROTOCOL.md#errors) says:
  “On channel 0 with `id` it answers a request. On channel 0 without
  `id` it precedes closing the connection.” The native route returns
  Server for that second case. It does not itself close the connection.
  `ArrivalProof.matched` joins the allocation in [begin](Begin.lean)
  given the same entry is still present. It does not establish that a
  server received, processed or answered this particular request.
- [Install the event sender](Arrival/FunsExternal.lean) and return the
  paired receiver key. Supply the permits of a fresh queue. Check the
  replaced slot, not whether a previous receiver can still yield a
  buffered event.
  The 1 MiB queue charges the payload, the 10-byte header and the pinned
  504-byte `Queued<Numbered>`. Allow usize room for header and payload.
  With all permits free check 1,048,062 payload bytes and one more.
- As for the [inbox](#native-attachment-queue), supply the closed bit,
  permits and result of each post. A closed receiver clears the event
  slot. Full returns Desync without clearing it in this turn. Check
  [route cancellation](#native-route-cancellation) separately. These
  proofs stop before the async reader acts on the return, scheduling,
  receiver delivery or subscriber application.

### Native request completion

[Follow request, finish and call](../../../crates/client/src/connection.rs)
through [the extraction](settle.py). A Reply selects a one-shot receiver
by endpoint, not by the numeric request id.

- [The adapter](Settle/FunsExternal.lean) calls the translated
  `begin`. A local failure must return without waiting or decoding.
  On success, supply the completed wait by physical receiver key.
  A delivered result or server error wins over a later connection
  error. If the sender disappeared, use the status of the connection
  on which the caller invoked `finish`, falling back to Closed.
- [SettlementProof.received and rejected](SettlementProof.lean)
  join [channel-zero callbacks](#native-channel-zero) given the same
  physical endpoint, an accepted send and the corresponding completed
  wait. Use distinct keys across connections, including when their
  numeric ids coincide. The calls to `begin` and `finish` in
  `request` use the same connection. The standalone `finish` API
  does not enforce this pairing.
- For `call`, supply the decoder result by value key and requested
  target type. The UTF-8 method name must fit in u32. For `submitted`,
  the admitted REQUEST body plus its 10-byte header must fit in usize.
  Check the exact method and error arguments for a failed
  decode. The model does not format the diagnostic, parse JSON, run
  callbacks, schedule waits or prove progress or reply delivery.

### Native outer terminal replies

[Expect](../../../crates/client/src/expect.rs) matches shapes, not senders.
With passthrough enabled, `write_pty` arms each recognized response;
`size` and `color_scheme` arm CSI t and CSI ? n and return no answer.
[Compare](OuterProof.lean) the queue after each call with the
[model](../../../spec/V2/Outer.lean). Check both clock sites:

- `arm` calls `Instant::now()` inside the passthrough branch as it
  appends each shape. In `write_pty` that is after recognition, before
  advancing `pos`. [Supply](outer.py) a nanosecond reading per such
  offset, not one time for the batch or the program's query.
- `expire` samples once before `retain`. `expects_string` and `filter`
  each call it on entry. These samples can differ even within one
  [keys call](../../../crates/clankermux/src/attach.rs). Subtraction
  saturates at zero. Entries aged two seconds or more drop out. An
  empty queue bypasses scanning. Otherwise `filter` fixes string mode
  once, consumes the first matching expectation per sequence and keeps
  plain bytes, unmatched sequences and an incomplete suffix.

Check the [CLI limit](../../../PROTOCOL.md#input-and-viewport) on both
sides of expiry. `cursorAnswer` passes ESC [ 1 ; 2 R at exactly
2,000,000,000 ns but consumes it one nanosecond earlier. `typedFirst`
arms with ESC [ 10 ; 5 R. Typing ESC [ 1 ; 2 R at 251 ms
consumes the expectation. A genuine answer at 752 ms then passes.
The recognizer ignores the two numbers. Check both actual Rust shapes
in [verify-scan.rs](verify-scan.rs). The times in the witness are
relative to arming, not measurements of the clock.

[Extract](outer.py) the handler methods as inherent methods. The deque
model assumes allocation succeeds and filter indices fit `usize`.
[Check](diagnostics.py) the two missing iterator fields against both
`any` calls and the `position` call in Charon. Follow the predicates
through [any](Gate/FunsExternal.lean) and [position](Recent/FunsExternal.lean).
In a disposable copy, change `< EXPIRY` to `<= EXPIRY` or replace
`remove(i)` with `remove(i + 1)`. Require a source review stop, then
update just that digest and retranslate. The first change breaks
`keep` in the expiry proof. The second breaks `applyFilter`.

### Native input units

With string recognition enabled, ESC ] 7 BEL is one sequence. Without
it, ESC ] is an Alt key and the next two bytes are plain. The [byte
rule](../../../spec/V2/KeyScan.lean) also covers malformed input. CSI
stops before an invalid byte. A string ending in ESC is incomplete.
Follow ESC with anything except backslash and that ESC starts the next
unit. These are native choices, not new wire rules.

- [classify](KeyScanProof.lean) checks the projected [scan](../../../crates/client/src/vt.rs)
  for every slice and both modes. Inspect the two branches of Plain,
  all five generated string loops, the CSI loop and SS3. The [slice
  model](KeyScan/FunsExternal.lean) uses the shared head operation and
  runs the translated predicate through [locate](Recent/FunsExternal.lean)
  for the slice iterator's position override. Check first match, not
  just that the result indexes ESC.
- [The join](KeyScanJoin.lean) uses the successful translated result at
  each position. It establishes Scanned and checks both Expect methods
  against the same unique [partition](../../../spec/V2/KeyUnits.lean),
  including an incomplete suffix. Supply a shape function of the actual
  sequence bytes and a timestamp per callback position. Filtering also
  needs the original queue length to fit usize. In `cursorAnswer`,
  supply CSI R for one complete callback sequence and the input
  ESC [ 1 ; 2 R. Filtering empties the queue on both sides of the
  cutoff. [Reply recognition](#native-reply-signatures) supplies the shapes.
  [Shortcut routing](#native-detach-shortcut) follows the filter. Engine
  behavior, clock readings, stdin boundaries and framing remain outside.
- Keep the scanner separate so other callers can use the same
  translation without importing the reply handler. Extracting
  `crate::scan` directly from `outer_vt.rs` fails on early returns in
  loops. Lowering the returns alone still fails with `enumerate` and
  `skip` present. Compare the
  [projection](outer.py): save the result before breaking, index CSI
  from byte two, increment only on continuation and rename Scan to
  avoid a duplicate discriminant instance. Trust these substitutions.
  [Compare both Rust versions](verify-scan.rs) with [33,412 cases](KeyScanVectors.lean)
  from Lean. That comparison does not prove equivalence.

In disposable copies, make BEL terminate DCS, consume the invalid CSI
byte or wait for a fourth SS3 byte. Check the source guard first. After
reviewing just that digest in the copy, re-extract. Require the affected
proof and the separate comparison to fail. Also start the projected CSI
index at three without changing the original. Restore and repeat.

### Native reply signatures

[The rule](../../../spec/V2/KeyShape.lean) identifies the expected
reply, not its sender. For example, ESC P 1 + r 3 ST and ESC P 0 + r 4 ST
share the DCS signature + r. A different status digit or payload does
not distinguish them. A CSI signature keeps the initial private byte,
the intermediate bytes and the final byte. OSC keeps the initial
decimal digits. APC keeps the first byte after ESC _. SOS and PM have no
signature. This describes local passthrough, not palette resolution.

- [recognizeShape](KeyShapeProof.lean) compares the translated
  [recognizer](../../../crates/client/src/vt.rs) with the rule for
  every slice. Both dispatch on byte two without checking byte one.
  The scanner decides which slices the client offers. Check the
  [library models](KeyShape/FunsExternal.lean): `split_last` uses all
  but the final byte as rest and ASCII digits run from 48 to 57.
  Both projections use the translated `Option::filter`.
- `observed` and `partition` pass the translated result into the
  scanner join. `filtering` and `arming` use no external recognizer.
  `cursor` and `typedFirst` use translated recognition for ESC [ 1 ; 2 R
  and ESC [ 10 ; 5 R. Neither proves who sent the bytes. Keep the
  previous clock and queue bounds.
- Direct extraction fails on a higher-ranked lifetime for
  u8::is_ascii_digit. A closure instead hits an internal Iterator
  translation error. Aeneas cannot match the contexts with the
  indexed CSI loop inline. Review the [projection](outer.py):
  rename the enum, turn filter, take_while and skip_while into
  indexed loops, and move the CSI collector to a helper. These
  substitutions are trusted. [Compare both versions](verify-shape.rs)
  against the [14,735 Lean cases](KeyShapeVectors.lean).

In disposable copies exclude byte 47 from CSI intermediates, lower
the DCS upper bound to 125 or read the APC kind at index one.
Check the guard, then review the digest only in that copy. Invert either
projected digit test. Require the affected proof and the comparison
to fail independently. Restore and repeat.

### Native key buffering

[Two reads](KeyDrainProof.lean) at a fixed string mode illustrate the
25 ms deadline. With `41 E2 82` the client drains A and holds `E2 82`.
Append `AC 1B`: the client drains € and keeps ESC with the original
deadline. A flush drains everything, including a lone ESC.

What counts as incomplete depends on string mode at each read. If the
last string expectation expires between reads, `ESC ] 1 1` followed by
`x` can drain without an OSC terminator or a flush. The client now
treats `ESC ]` as a two-byte sequence. This changes the cut, not the byte
conservation or deadline rules.

- [The rule](../../../spec/V2/KeyPrefix.lean) describes buffering,
  not UTF-8 validation. Search backward for a byte outside 128–191.
  Count the lead and its following bytes. Hold that suffix only if
  the count is below the width. C0 and F7 can hold bytes. F8 cannot.
  A run of continuation bytes without a lead holds nothing. A held
  suffix ends processing even when a complete escape follows it.
- [search and withheld](KeyPrefixProof.lean) check that rule for
  every slice. The [projection](outer.py) lowers rposition to a
  backward index, preserving the predicate. Trust the substitution.
  Direct extraction of utf8_tail fails to match contexts at the
  lead-width selection. `walk` and `complete` check the actual
  [complete_prefix](../../../crates/client/src/vt.rs) loop with
  both scanner modes, including checked slice and offset arithmetic.
- [drainInput](KeyDrainProof.lean) checks the excerpt of
  [Shell::keys](../../../crates/clankermux/src/attach.rs) between
  mode selection and filtering. Supply flush, mode and now. Treat
  the clock as nanoseconds. Assume adding 25 ms is representable
  when the suffix is nonempty and no deadline exists. Only this branch
  reads the clock for the deadline. Keep only `pending` and `keys_at`.
  Compare the [range and drain models](KeyScan/FunsExternal.lean)
  with `Vec::drain(..n)`. `collectAll` follows the translated collect
  call using the model of `Drain::next`. Match both missing iterator
  fields in KeyScan.log to the [checked dispatches](diagnostics.py)
  for slice `position` (override) and Drain `collect` (default).
- With a terminal present, `receive` joins the calls in their intended
  order. Only [the compiled probe](verify-prefix.rs), not a proof,
  checks that `Shell::keys` passes the mode from `expects_string` to
  `complete_prefix` and the drained bytes to `filter`. The two expiry
  checks can see different times. The timer uses a separate reading.
  Assume successful allocation and a queue length that fits `usize`.
- `twoReads` supplies the append between calls. Neither the proof nor
  the probe checks the stdin append, the choice of read versus timeout,
  the no-terminal branch, scheduling or delivery. The
  [shortcut proof](#native-detach-shortcut) joins the excerpts for either
  branch. Its probe runs the caller with and without a terminal.

[Compare](verify-prefix.rs) all 9,378 [vectors](KeyPrefixVectors.lean)
with raw and projected Rust. Check each with an absent or existing
deadline, flushing or not. The [raw caller](raw-key-input.rs) keeps
`Shell::keys` intact. A substitute filter records the bytes and returns
nothing, so this check stops before shortcut handling.
In disposable copies change the F7 bound, release incomplete bytes,
invert flush or reset an existing deadline. Require guard rejection,
then review just the changed digest there, re-extract and require
independent proof and comparison failures. Corrupt either dispatch
target in the LLBC and require diagnostic rejection. Restore and repeat.

### Kitty keyboard input

For the native detach shortcut, [kitty_key and kitty_release](../../../crates/client/src/vt.rs)
parse the bytes between ESC [ and u. Try these cases:

| Body | Result |
| --- | --- |
| 92;197:2 | Code 92, Ctrl. Subtract one from 197 and discard both lock bits. |
| 100::68;; | Code 100, no modifiers. The second field is empty. |
| 100;:3 | Release. An empty modifier leaves the event field intact. |
| 100;: | Invalid. An empty event is not an absent event. |
| +4294967295;0 | Maximum u32, no modifiers. A leading plus is valid. |

[parsed and classified](KeyEventProof.lean) relate the translated
parser and both public functions to [the byte rules](../../../spec/V2/KeyEvent.lean)
for any slice. Check [the models](KeyEvent/FunsExternal.lean) against
the standard library. The whole body must be UTF-8, even ignored text.
After validation the two ASCII separators cannot divide a multibyte
character. The [Gate model](Gate/FunsExternal.lean) and the rule share
[decimal accumulation](../../../spec/V2/Settings.lean). Both rely on
Lean's UTF-8 and byte splitting operations. They do not prove Rust's
library implementations. Check the optional plus, the u32 limit and
byte equality for the two literal prefix and suffix patterns.

For the raw diagnostic, extract kitty_key and kitty_release from
outer_vt.rs without the split wrapper. Aeneas stops at
core/src/str/pattern.rs:99 with “Unimplemented”. [The adapter](outer.py)
wraps the three split calls in a local `Parts` iterator. The separator
arguments, `next` calls and their order stay in the translated parser.
The adapter trusts `split` to produce the fields in order, including
empty fields, and `next` to return one and advance or report exhaustion.
[Compare both Rust versions](verify-events.rs) with the
[13,648 examples](KeyEventVectors.lean), including each byte value
at every position in three sequences. In a disposable copy, change
the release value, retain a lock bit or change the default event.
Check guard rejection, refresh only the reviewed digest, then require
independent proof and comparison failures. Restore and rerun.

### Native detach shortcut

Check the [end of Shell::keys](../../../crates/clankermux/src/attach.rs)
against [the shortcut rules](../../../spec/V2/KeyRoute.lean).
The caller rescans the filtered bytes using the **first** observation
of whether to scan strings. It consumes a plain run one byte at a time,
a whole control sequence, or all remaining bytes for an incomplete
sequence. That differs from the filter, which takes a whole plain run.

With `01` configured, `01 64` returns `Detach([])`. `01 65` returns
`Send` with both bytes (all hex).

Try a raw 1C prefix and Kitty ESC [ 92 ; 5 u, its Ctrl+backslash
equivalent. The first prefix arms. A release joins the buffered bytes.
While armed, an unmodified d returns the earlier output with `Detach`.
The shortcut and the rest of that batch stay out of the output. For
example, `61 1C 78 1C 64 62` returns `Detach([61,1C,78])`. Check these
three complete batches against the literal results in `examples`. A second
prefix instead replaces the held bytes in the output. Any other key
follows the held prefix and releases.

[walk and process](KeyRouteProof.lean) use the translated scan and
Kitty functions through [three calls](KeyRoute/FunsExternal.lean).
Assume successful allocation and room in `usize` for the armed bytes
plus the bytes supplied to the loop. Releases can accumulate across
calls.

[receive and noTerminal](KeyRouteJoin.lean) connect the drain to the
shortcut loop. With a terminal, route the filtered bytes using the
first string observation. Without one, use the drained bytes and disable
strings. Because [filtering cannot add bytes](../../../spec/V2/Outer.lean),
it suffices to bound the pending bytes before the drain plus any armed
bytes. Keep the expectation queue bound and supply the clocks and flush
choice.

[offer](KeyRouteJoin.lean) gives the [keyboard branch](CliLinkProof.lean)
the exact bytes from either return, including those before a detach.
Detach stops even if a call fails. Empty output, read-only mode or a
down link suppresses both claim and INPUT. The later CLOSE is separate.
Otherwise expect channel 1 INPUT alone unless the peers negotiated
`active-size` and the batch counts as typing. Then a
claim for the current size comes first. Only a successful local claim
leads to INPUT, which can still fail. See [batch](../../../spec/V2/CliLink.lean)
for the four outcomes. [keyboardChoice](ActivityJoin.lean) replays the
batches since reset and classifies the exact shortcut output. The proof
stops at the local attempts, before delivery.

[lateCursor](KeyRouteJoin.lean) follows `ESC [ 1 ; 2 R` at age two
seconds or more through expiry, an unarmed shortcut loop and a single
INPUT attempt. Use a writable connection and a fresh
classifier. Modified F3 can produce the same bytes. The proof checks
the [documented limit](../../../PROTOCOL.md#input-and-viewport), not
who sent the bytes, clipboard access or the browser.

The full caller with a substitute terminal stops at the match on
the optional terminal before filter (“Unimplemented” on built MIR).
The [adapter](outer.py) projects the state fields used after that match
and supplies the resulting bytes. Use built MIR: the default and
optimized attempts reject nested borrows. Keys and Scan are renamed
to avoid duplicate discriminant instances with CliLink and Outer.
Compare the guarded excerpt and its arguments with the caller. The
extraction does not prove the wrapper or the selection of a ready event.

[Compare both versions](verify-route.rs) on the
[6,680 shortcut cases](KeyRouteVectors.lean). The raw caller runs with an
identity filter and, for the non-string mode, without a terminal.
The separate [deadline check](verify-prefix.rs) uses a filter that
returns nothing. In disposable copies turn a whole plain run into
one key, invert the repeat check or detach on e instead of d. Require
the guard to reject each edit. After reviewing the digest in the copy,
re-extract and require independent proof and comparison failures.
Restore and rerun.

### Native CLI retry and reporting

Follow the [link and console branches](../../../crates/clankermux/src/attach.rs)
one turn at a time. [Extract](cli_link.py) the reconnect choices,
ATTACHED continuation, size calculation and send conditions.
Supply the selected arm, terminal size observation, filtered keys,
connection attempt and return value of the local `open()` call.

- A server or protocol error stops retries when the CLI loses the
  connection or a connection attempt fails. Other losses start a
  reconnect without replacing the attachment. Other failed attempts
  carry the updated delay into the next turn. A Desync while handling
  a frame instead selects `Fresh`.
- The [protocol](../../../PROTOCOL.md#errors) leaves OPEN retries to the
  client. In `recover`, `.reopening` means the local `open()` call on
  a reconnected link. If the client cannot register the channel or
  queue the OPEN, `open()` returns an error.
  [CliLinkProof.failedOpen](CliLinkProof.lean) checks that the CLI
  selects `Down` on that error. The initial OPEN is outside this loop.
- [Connection::open](../../../crates/client/src/connection.rs) returns
  success once it queues the OPEN, without waiting for a server reply.
  No theorem links that OPEN to a later ERROR or proves delivery.
  Given a parsed attachment-ending ERROR,
  [ClientReply.applied](ClientReply.lean) checks that `too_slow` selects
  `Fresh` and the other ending codes stop with `Failed`. See
  [Native GAP, CLOSED and ERROR callbacks](#terminal-attachment-responses).
- [cli_link.py](cli_link.py) matches the exact `Link::Down(reconnect(shell.opts.endpoint.clone()))`
  expression on a local error. For `Fresh`, it matches `Attachment::new()`
  and the reconnect call. [client_step.py](client_step.py) checks which
  response selects `Fresh`, not whether the reconnect runs.
- Check the sleep argument in nanoseconds. A new reconnect starts
  at 250 ms and doubles up to five seconds. Bound the previous delay
  by five seconds for the multiplication. The initial delay satisfies
  that bound and `failedConnect` proves every retry preserves it.
  [CliLinkProof.turn](CliLinkProof.lean)
  compares the whole loop body with the separate delay and retry
  decisions. Read the carried delay outside the body’s scope. In a
  disposable copy, cap `backoff` at 250 ms just before the sleep,
  before the connect or after the match. Each edit should break the
  turn proof independently of the source review guard. Do not infer
  when the executor polls or whether a reconnect succeeds.
- [CliLinkProof.measured](CliLinkProof.lean) checks the raw rows,
  columns, pixel dimensions, 80×24 fallback and exact cell division.
  The shell remembers the size and attempts a paint even when it
  sends nothing. Loss or `Fresh` saves the first disconnected size.
  Each connected turn remeasures before OPEN and resets the activity
  history, even on local OPEN failure. The local OPEN result is supplied
  for the observed automatic flag, read-only flag and size.
- [Handshake.advertisedSize](Handshake.lean) checks `active_size` against
  membership in the current WELCOME. It translates the `ACTIVE_SIZE`
  literal and predicate with the shared slice search and string equality.
  Without it, every writable OPEN offers size and a writable link sends
  untagged window changes. With it, explicit OPEN still offers size but
  automatic OPEN omits it. No cursor test selects the mode.
- On a negotiated writable link a window signal sends `follow` unless
  waiting for recovery ATTACHED. [accepted](CliLinkProof.lean) starts
  with a successful `Attachment::attached` and no reopen request.
  Supply the handler default for a snapshot. The continuation takes
  the stored status and policy, consumes the saved size even on send
  failure and attempts one follow for a running session if the geometry
  changed (including either cell dimension) or the policy is not `latest`.
  A same-link GAP does not trigger this step. Neither a signal nor a
  reconnect claims the size. `started` checks the initial sample and empty
  history. `recovery` composes arbitrary window changes while disconnected
  and waiting for ATTACHED. `sameLink` and `firstOnly` check that further
  ATTACHED notifications add no reports among windows and ordinary key
  batches until another disconnect. These are supplied turns, not scheduling.
- [input and detach](CliLinkProof.lean) take the returned bytes from
  `Shell::keys`. Empty, read-only and disconnected batches do nothing.
  Otherwise send unchanged INPUT on channel 1 unless a preceding claim
  fails. Claim once with the current size only when negotiated and
  `Activity::typed` says yes. The [adapter](CliLink/FunsExternal.lean)
  records every batch passed to the classifier since reset, even on
  claim failure. [keyboardChoice](ActivityJoin.lean) replays that history
  and uses the translated classifier's answer for the current batch.
- [history](ActivityKey.lean) starts from the translated default and
  checks **each** answer and the final state against the [byte rules](../../../spec/V2/Activity.lean).
  For example, split `ESC O` from `M`: only the second batch counts.
  Split a paste across reads: only the batch completing `ESC [ 200 ~`
  counts until `ESC [ 201 ~` ends the paste. Check [the adapters](ActivityModel/FunsExternal.lean)
  against `is_ascii_digit`, slice iteration and the separate translations
  of [scan](KeyScanProof.lean) and [kitty_key](KeyEventProof.lean).
- Aeneas rejects the borrowed paste delimiter and slice patterns in
  [the classifier](../../../crates/clankermux/src/attach/activity.rs).
  Review [the projection](activity.py) after any edit: a local array
  replaces the delimiter and indexed guards replace the patterns.
  The arm bodies still come from Rust. [The guard split](activity_parts.py)
  checks equality with the translation by `rfl`. The source hash only
  stops for review. [Compare both builds](verify-activity.rs) against
  [Lean answers and state](ActivityVectors.lean) byte by byte and at
  every two-way split. Try rejecting `ESC O M`, counting a Kitty
  release or counting the paste body again. Change the rule, projection
  and source separately; require a failing check in each case.
- Supply independent VIEWPORT and INPUT send results. `inputCount` counts
  attempts (zero, one or two), not successful writes. `rawInput` passes
  both arguments to [the outgoing encoder](Outgoing.lean) in order, with
  the INPUT call using the post-claim state if applicable. Supply a key
  for the entire viewport, matching queue observations only for attempted
  calls and successful packing only for an attempted INPUT. A claim can
  succeed and INPUT fail. Neither failure cancels a local detach.
- In a disposable copy, invert the OPEN flag, ignore changes in cell size,
  turn a follow into a claim, remove the claim failure return or drop the
  preceding bytes on detach. Check both source guards, update only their
  reviewed hashes, then require the corresponding translation proof to fail.
- The proof stops before the terminal reset and CLOSE. Run
  [the PTY tests](../../../crates/clankermux/tests/cli.rs) for the
  one-write case, a silent peer and an `input_overflow` before
  CLOSED. After queuing CLOSE, a writable shortcut detach waits
  up to 500 ms for EXITED or the end of the channel, even if
  the last INPUT came from a prior read. A signal interrupts the
  wait. The [router](../../../crates/client/src/connection.rs)
  ends the channel on CLOSED, an attachment-ending ERROR or a
  lost connection. A refused INPUT leaves it open. A matching
  `CLOSED closed` shows that the server processed earlier frames,
  not that the PTY write succeeded or the program read the bytes.
  The last keys can still be lost on input overflow, a competing
  close or timeout. If the CLI’s own 4 MiB receive queue overflows,
  it stops waiting before CLOSED.
- If only the 25 ms key timeout recognizes the shortcut (for example,
  after a matched color reply and Alt+]), a pending stdin read can
  take keys typed during the CLOSE wait.
- Test two writable PTYs with different sizes. Resize the unused one and
  reconnect it unchanged, then repeat after resizing it offline. Check
  the actual owner and grid, not just the presence of a follow. With both
  changed offline, the first writer back may win. Older peers can still
  take over on untagged reports. A wheel translated into arrow bytes is
  indistinguishable from typing. The proof does not measure user presence,
  check actual painting or cover the browser.

### Native outgoing queue

The [outbox](../../../spec/V2/Outbox.lean) charges for the encoded
frame, including its header. A local refusal need not mean that
nothing happened. During serialization, other calls can enqueue
frames. An OPEN can register a channel and then fail.

- [Compare](inbox.py) the body of `Connection::send_frame` and
  the generic queue methods with inbox.rs. Two extractions evaluate
  the widths and check the same queue code with a width parameter.
  [OutboxProof.dimensions](OutboxProof.lean) checks the pinned
  target's 40-byte `Queued<Vec<u8>>` overhead and 4 MiB limit. The
  [inbox](#native-attachment-queue) retains its separate 56-byte
  overhead. Supply permits and post results as for that queue.
- Check [OutboxProof.send](OutboxProof.lean) against the status reads
  and the `end_routes` call. Use the same route key. Read the first
  status before any queue attempt. A closed receiver, including a
  failed post after reservation, reads status again and falls back to
  Closed. Full requests cancellation and then reads status again. A
  different terminal reason can win. Without that second notice the
  extracted expect panics. This does not establish a reachable panic.
- `OutboxProof.checked` and `registered` connect a single REQUEST or
  OPEN offer to this queue using an error key. Supply distinct keys
  for distinct errors. Require a terminal notice only if this offer
  triggers cancellation. The missing-notice branch does not supply a
  return value to the caller.
  [The adapters](Inbox/FunsExternal.lean) observe lock results and
  cancellation calls, not the map updates, watch behavior, permit
  lifetime, scheduling or transport writes.
- `OutboxProof.Example.boundary` applies `checked` with 100 free
  permits. The 50- and 60-byte frames succeed without a terminal
  notice. A refused post of the 50-byte frame returns Closed, also
  without a notice. The 61-byte frame costs 101 and
  returns the supplied Desync after cancellation. Requiring a notice
  for every hypothetical full queue would exclude the first two calls.

### Native route cancellation

A full outgoing queue requests cancellation. Check the
[locked turn](../../../crates/client/src/connection.rs) against
[the model](../../../spec/V2/Termination.lean).

- Start with the table observed after a successful lock. Supply
  [the entries](Terminate/TypesExternal.lean) in drain order.
  [The extraction](terminate.py) uses a vector for those entries,
  one physical key per channel sender, pending endpoint and event sender,
  and a status slot for watch borrow and replacement. Clearing the
  stored event sender does not destroy the caller’s receiver. Check these
  substitutions against `end_routes` before trusting a rerun.
- [TerminateProof.drain](TerminateProof.lean) checks the translated
  loop, the fields it clears and the new status. Only Desync attempts
  a TooSlow frame, once per open channel. Closing channels get none.
  [The adapter](Terminate/FunsExternal.lean) calls the translated
  `loss_frame` and `Sender::end`. Supply the JSON bytes indexed by
  message, a u32 length bound for both message and payload, and each
  post result. A failed post still counts as an attempt.
- `pressure` and `raced` connect [send_frame](#native-outgoing-queue)
  to this turn. Use the table for the observed route key and read
  the resulting notice. Another terminal reason can win before the
  lock. A later cancellation leaves that reason and table intact.
  The proof does not cover map iteration order, locks, wakeups,
  delivery or peer observation.

### Native reconnect

[ResumeProof](ResumeProof.lean) checks the next automatic OPEN given a
later connection and the same session. On a retryable link loss, keep
the attachment: only Streaming offers the cursor, including its old
incarnation even after a server restart. Supply a decoded `too_slow`
or a streaming OUTPUT at the wrong offset instead. Both select `Fresh`.
The bad OUTPUT produces no callback and leaves the cursor unchanged.
The CLI takes the [disconnect alternative](../../../spec/V2/Reopening.lean):
replace the attachment and the link, then omit `resume`. Check that
interpretation of `Fresh` against [run](../../../crates/clankermux/src/attach.rs);
the adapter does not run the disconnect or establish a new connection.
With channel 1 available, check the exact request at the local queue
offer. Success depends on that offer, not a reply from the server.

[NegotiationProof](NegotiationProof.lean) starts with no peer or open
channels. Supply a version 2 HELLO, scope and engine strings within
the u32 byte bounds, and a matching WELCOME decode for the model's
compact JSON within the default frame limit. Check channel 0, version 2
and the capability list on the sender; the client does not validate the
channel or version. Change other capabilities without changing membership
of `active-size`: the native OPEN and attachment state must stay the same.
For a typed automatic OPEN on channel 1, supply the lookup result and
valid session state. Check scope before lookup and engine after lookup.
Try a missing engine: HELLO succeeds, but OPEN for an existing permitted
session fails with `engine_mismatch`. A decoded `version_mismatch` during
reconnect stops the CLI before OPEN. These are separate observations,
not proofs of JSON decoding, delivery or eventual reconnection.

[The receiver](../../../crates/client/src/attachment.rs) keeps the old
cursor's incarnation when a new WELCOME arrives. It offers a cursor
only from Streaming. On ATTACHED it records the new cut and session
**before** checking the snapshot or the previous terminal. Even a
rejected resume can change those fields.

- [Handshake.welcome](Handshake.lean) checks the announced continuation
  cap. On a snapshot, even zero bytes, supply a successful handler
  default and [decoder setup results](ClientStep/TypesExternal.lean).
  Check creation, the bound requested on that decoder, an empty held
  list and zero charge. Neither the decoder's enforcement nor the
  payload's declared length is proved.
- [Handshake.submitted](Reopen.lean) checks [CLI open](../../../crates/clankermux/src/attach.rs)
  through the arguments at `Connection::open`. Channel 1, no profile,
  no viewport for read-only or negotiated automatic OPEN.
  [The extraction](client_step.py) records
  those arguments instead of sending JSON.
- `Handshake.linked` compares the same typed fields to the server's
  [candidate](../../../spec/V2/Opening.lean) on a reachable stream with
  byte count fitting u64. This assumes transfer to the server and entry
  to that gate. A candidate is not a retention guarantee.
  `Handshake.retention` starts from a valid retained cursor, the same
  incarnation and [actual stream writes](Reconnect.lean). After writes,
  GAP checks byte and marker retention.
- [Handshake.echo](Echo.lean) follows the CLI offer to the [later
  retention check](Accepted.lean). Keep the session ID and cursor
  incarnation fixed. Use a live stream, a nonfuture marker and a
  channel 1 task with no packet. After writes, a miss leaves that task
  empty for snapshot capture. A hit returns ATTACHED without a snapshot:
  the packet carries the offered cursor and the current session view.
  Supply typed transfer of that session, preserving its ID. Verify that
  the client replaces its session but keeps its terminal and full cursor.
  This does not prove admission, transfer or metadata decoding.
  In a disposable copy, put the current end in the resume packet or
  drop the client terminal. Re-extract and check which side fails.
- [NativeReconnect.retained](NativeReconnect.lean) joins that hit to
  [one fresh batch](ResumedBatch.lean). Start from a retained, aligned
  cursor on a reachable stream. Keep it retained across the writes.
  Require legal finality, room for the 65,536-byte pull and marker
  arithmetic, and a matching WELCOME frame limit from 9 to 1,048,576.
  If bytes or markers remain, the batch cannot be empty. An exited
  ATTACHED description still leaves the native terminal Streaming.
- [NativeBatch.output](NativeOutput.lean) takes any OUTPUT linked by
  [the server batch](BatchWire.lean). Supply the exact bytes from the
  [owned encoder](Writer.lean) at the decoder's unread position, followed
  by any suffix. At the same frame limit, [next_frame](Decode.lean)
  returns OUTPUT with the original channel, correct length and payload,
  leaving precisely the suffix unread. Use those fields unchanged in
  the [client frame](../../../crates/client/src/connection.rs). This
  derives the OUTPUT receipt, not delivery or routing.
- [NativeBatch.receive](NativeBatch.lean) applies a matching batch in order.
  Supply the received frames, matching session ID, exit and exited status,
  decoded marker fields and successful resize replies on reached states. Check each translated dispatch,
  terminal work, final cursor and callback arguments in order. The
  [observer](ClientStep/FunsExternal.lean) leaves the terminal untouched;
  this excludes mutations by the CLI's paint callback. The client ends
  exactly when the batch includes EXITED. In a disposable copy, start replay
  from the description's status instead of Streaming. The join must fail.
  This does not prove JSON decoding, delivery, scheduling, held frames
  during bootstrap or terminal rendering.
- [NativeReconnect.Example.replay](NativeExample.lean) uses the writes
  from the [scoped example](ScopedJourney.lean), not its web connection.
  Start with a streaming native terminal after A at (1,0). On channel 1,
  check a retained offer and ATTACHED, decode the batch's B from its
  encoded bytes, then apply B and EXITED 17 to end at (2,1). The
  example supplies synthetic pages, including a newly registered
  viewer on the later page. Registration, session transfer and the
  marker's typed decode are inputs. Change the channel in the decoder result or
  consume the first byte of the suffix to break the general check.
- [HeldReplay.receive](HeldReplay.lean) starts instead with a visible
  terminal and empty queue during bootstrap, non-exited session metadata,
  and a fresh batch starting at the same cursor. Supply the matching
  stream frames, marker decodes and room for the marker plus the frame count.
  [HeldPrefix.prepare](HeldPrefix.lean) dispatches OUTPUT until the
  first marker. Check the terminal writes, callbacks and cursor there.
  [HeldQueue.enqueue](HeldQueue.lean) queues the rest, including later
  OUTPUT, in arrival order. Count payload bytes plus 40 bytes per frame.
  Exactly 4 MiB fits. The first excess ends this attachment with Desync.
  Supply the decoder’s separate `into_terminal` result for that branch
  after any immediate writes. Desync does not prove that the returned
  terminal retains those writes.
- On a fit, give the decoder one more SNAPSHOT chunk and SNAPSHOT_END.
  Only the tags are checked here, not correspondence to server chunks.
  Supply successful append, drain, visible terminal, FINISH and ownership
  transfer. Append sees the terminal after the immediate writes.
  Replay starts with the transferred terminal's work log; the decoder
  may change it. Check the held callbacks and final offset, marker
  and phase. A refused resize consumes its marker and records the resize
  attempt, but emits no callback for it or the remaining frames.
  The attempt list pads the unvisited tail with decoded bodies, not
  calls. In disposable copies, charge the whole batch, move the failed
  cursor back or report the rejected resize. Each proof must fail.
  These checks assume the same read-only observer and do not verify the
  decoder, rendering, transport, JSON or arbitrary chunk interleavings.
- `Handshake.afterHeld`, `discarded`, `terminal` and `keep` describe the
  offer **if** the caller opens the same attachment again. No transport
  outcome, retry policy, delivery or progress follows.
- `Handshake.recovery` checks the error branch in `following`. For a
  Desync, `Fresh` stands for dropping the link and creating an attachment.
  Check that its next login has no resume cursor, given a connection.
  The CLI does not request the [specified CLOSE](../../../PROTOCOL.md#stream-frames)
  here. Dropping the link is not a CLOSE frame.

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

Trace the callers separately. [Connection::receive](../../../crates/server/src/connection.rs) checks direction, channel and JSON body limits. Both `encode_parts` and `encode_json_frame_with_capacity` call the header writer. The [WebSocket server](../../../crates/server/src/ws.rs) checks a complete message with `parse_frame` but slices the payload again. The stream decoder in frame.rs calls only `parse_header`. The [native attachment](../../../crates/client/src/attachment.rs) uses `parse_output` on the resulting payload.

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
| `V2.Payload.profileShape`, `viewportShape` | A report with u16 dimensions and optional u32 cell sizes produces the sender shape, with profile and intent only if supplied. Shape precedes nonzero size and colour semantics. |
| `Payload.profileProjection`, `profileJson` | For every typed Rust profile, projecting through the size model produces the same JSON as reading fg, bg, cursor and scheme directly. Swap fg and cursor in `Sizing.profile`: this proof must fail even when the two conversions still round-trip. |
| `Payload.read`, `write`, `sends`, `roundTrip`, `witness` | Both Rust conversions succeed for all typed inputs, agree with the projected fields in both directions and are inverses. The flattened report satisfies the sender shape. No claim about serialization, decoding or the server's action. |
| `Payload.defaultSize` | The Rust SizeInfo default agrees with a new size state for every initial dimension: latest, no owner. Follow [size_default](entry.rs) to the generated defaults for SizeInfo, SizePolicy and Option in Model. The codec probe separately checks Session when size is missing. |
| `Payload.check`, `checkCases` | For every typed ViewportWire, the server size check on the converted report agrees with `V2.Size.valid` on the original columns and rows. The witnesses accept 81×24 and reject 0×24. This does not prove Serde or the connection dispatch. |

Run `cargo xtask protocol --check` too. [Payload examples](../../../spec/PayloadExport.lean) compare the allowed shape with direct decoding of VIEWPORT, reading RESIZED and parsing list params after conversion to a JSON value. A repeated known key in VIEWPORT fails. A repeated list cursor can reach the parser as just the last value. A null profile fails, but a null cell width or intent decodes as absent. An unknown intent fails. A receiver also accepts `{"dark":null}` for a dark scheme, and the native client accepts a positional array in place of a RESIZED object. None of these tolerances changes the sender rules. Keep the [strict server tests](../../../crates/server/tests/strict.rs).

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

Compare typed coordinates with the [vectors](../../../crates/proto/vectors/messages.json). In a scratch copy swap the Serde names of `Resume.offset` and `Resume.marker`, keeping the schema names. The catalog and round trip still agree, but `open/full` decodes to offset 2, marker 1024. The probe must reject the swapped offset. Check the reverse direction with a resume beyond 32 bits and an ATTACHED cursor distinct from the session's. Compare OPEN omissions and nulls with the Lean shape. The probe also checks named fields in VIEWPORT, attachment frames and selected method results, plus method schemas and examples and the names and summaries of methods, events and frames.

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

[The extraction](snapshot.py) copies the constants and four Rust functions verbatim, without linking Ghostty. Compare snapshot.rs with native.rs in the check directory and inspect all three loops in Plain/Funs.lean. Check that [lib.rs](../../../crates/ghostty-vt/src/lib.rs) still declares the module in the [2024 edition](../../../Cargo.toml). The digest covers everything outside the two scanner ranges, including the decoder and tests. If it changes, inspect the excluded diff, imports, attributes and call sites before updating it. Never patch the extracted Rust.

The same adapter copies `Source` and lifts `compact`, `push` and two assignments to `next_record` onto it, replacing each `self.source_mut()` borrow with `self`. Check that the real calls still return the same live, exclusively borrowed source. Aeneas does not translate the raw pointer dereference. Compare the lifted code with `Source.compact`, `Source.push`, `Source.store_ready` and `Source.store_step` in Plain/Funs.lean.

For buffer B and position P, a complete header needs ten bytes at P. The first two give the tag and the next four give length L, both little-endian. Ignore four checksum bytes. A complete record also needs L bytes of payload. Its end is E = P + 10 + L. The claims hold on arbitrary bytes, not only valid snapshots.

| Claim | Result |
| --- | --- |
| `headerLen`, `envelopeLen` | Record headers and the initial envelope each occupy ten bytes. |
| `scannerRoom` | Sufficient bounds: max(buffer length, P, 10) + 10 and buffer length + u32::MAX fit usize. The proofs also work with the second bound replaced by E fitting at every full header in B, including unaligned ones. |
| `recordShort`, `recordFull` | `record_at` returns the tag and E exactly for a complete record, otherwise None. |
| `readyFrontier` | From byte ten, skip complete records up to and including the first READY (5). Return its end. |
| `stepFrontier` | From P, scan to the first complete FINISH (6), image payload (9) or PAGE (3). Return its end for 6 or 9. For 3 continue with the rule below. |
| `lookFrontier` | After PAGE, skip complete unknown records (0 or above 10). Include placements (10) through the end. For tags 1–9 require only a complete header and return its **start**, which may be P itself. |

Each scan returns None at the first missing required byte. Continuing consumes at least ten bytes. The [library model](Plain/FunsExternal.lean) assumes the widths of u16 and u32. [Shared contracts](Library.lean) handle inclusive range membership using the supplied comparisons and propagate Option failure. This does not prove snapshot validity, checksum or version checks, FFI behavior, page application, capture consistency, rendering or browser behavior. Run `ZIG=$(mise which zig) cargo test --locked -p ghostty-vt` for real snapshots, including Kitty image history in chunks of 1, 7 and 4,096 bytes.

### Scoped journey

Follow [one interact session](ScopedJourney.lean) across two connections.
Check the [canonical session and incarnation UUIDs](ScopedFixture.lean),
proxy decision, callback and both WELCOME calls. Channel 7 names a
different installed viewer and close sender on each connection. Check
that each new row's `since` matches the registration clock. The viewer IDs
differ by registry issuance, not by a connection epoch. Start with a live
page for `/bin/sh` and the default 2,048-byte text limit. The proof
does not cover launch or derive this page from a spawned child.

1. Start without a resume cursor. [Capture the registered page](ScopedStart.lean)
   at (0,0). ATTACHED advertises 30 bytes. The boundary scanner finds
   READY at byte 20. An idle pull admits the last ten bytes, SNAPSHOT_END
   and the commit. Use the resulting task and cursor for the first batch.
   [Check the scanner](SnapshotStepProof.lean) against each prefix of
   those writer offers. From byte 20, the native next step needs all
   ten FINISH bytes and stops at 30. With READY consumed and removed
   before the last push, scan the retained FINISH at zero and stop at
   ten. This tests framing, not whether Ghostty would decode the image.
2. Use [the installed slot](ScopedEntry.lean) to enqueue `q`. Check that
   the selected viewer receives the last-input timestamp and carry that
   row into withdrawal. Append `A`, [pull and apply it](ScopedBatch.lean),
   and check that the client has not ended.
3. Supply a disconnect, not a CLOSE frame. [Check cleanup](ScopedLoss.lean):
   the projected pending owner is cleared, late completions are silent,
   the task sees a disconnected receiver and the installed viewer leaves.
   Check the retained page and disconnected close event. Append `B` and
   check [Session.end](Life.lean) on that stream. Its projected stream,
   timestamp and exit 17 update the withdrawn page for the second OPEN.
   The lifecycle projection uses empty terminal effects and revision zero.
4. Offer the applied (1,0). Check ATTACHED at (1,0) **without** a snapshot.
   Only EXITED at (2,1), not the description, completes replay.
   [The laws](../../../spec/V2/Scoped.lean) derive playability and pin
   `AB` and exit 17 through later link changes until page detach.

[The retained case](ScopedJourney.lean) also takes an arbitrary valid
live history, its end cursor, and any byte suffix followed by one exit.
Supply the corresponding reachable stream, exited page with no viewers,
default negotiated limits, room for cursor arithmetic, scoped admission
inputs and retention at that cursor. No intervening resize or new
incarnation. The proof derives the offer, registered viewer, echoed
cursor and [batch calls](ScopedBatch.lean). A caller's accepted offset
and marker alone do not establish this history.

While EXITED is pending, [preflight](Preflight.lean) on the retained
stream returns neither GAP nor a coalescing delay. Each translated
fresh pull has a 65,536-byte budget. At or below that limit, including
no bytes, the batch contains the one exit descriptor. For a longer
suffix the batch offers exactly 65,536 bytes, leaves the marker
unchanged and keeps the task incomplete. Feed the returned cursor and
activation state into another pull on the same stream. This projection
does not carry the runtime's updated `last_output` clock. The pending
exit makes the pull urgent regardless of that clock. The [combined
outcome](../../../spec/V2/Scoped.lean) applies the same rule at 131,072
bytes. Replay assumes the events reach the client in order and their
operations succeed. No second poll or delivery is guaranteed.

For both pulls, [match every OUTPUT descriptor](BatchWire.lean) to its
event in order. Preserve channel, offset and both slices through the
[owned writer twin](Writer.lean) and parse the resulting frame. Also check
[the snapshot chunks, READY and END](SnapshotPackets.lean), including
empty marker bodies. For each offer use the negotiated default limit,
a writer with `closing = false` at or below high water and a supplied
queue outcome. These are individual offers, not a queue history or
delivery proof. The original nested borrow and JSON serialization
remain outside the join.

[The stale branch](ScopedReplace.lean) contrasts two calls at the same
lost boundary: a live pull would detect GAP, whereas OPEN declines resume.
Check the replacement cut against the exited view and its screen witness.
The [fresh pull at the captured cursor](ScopedReplace.lean) has an empty
frame list, unchanged budget and task on that stream. Require room for
the offset plus the budget and a frame limit above eight bytes. This
does not prove the snapshot arrived or that the viewer ran the pull.

Supply decoded requests, live input state, queue acceptance, PTY writes,
exit and the order of observations. The proof does not infer output from
input. The owner and channel projections are separate: supply the pending
map, the sender lifetime and the receiver observation. Neither Rust state
drop nor scheduling, parking, transport, the browser or pixels follow.
The stale branch needs a coherent replacement image.

In disposable copies change the scope to watch, the UUID to a short key,
the READY tag, advertised length, END flag, sender, disconnect observation,
retained viewer, second page or resumed offset. Swap the two OUTPUT slices,
omit a writer attempt or change EXITED to a nonterminal result. Require
the corresponding proof to fail each time.

### Web mount

Use the existing worker tests with the pinned WASM. From
`web/packages/clankermux`, run
`pnpm exec vitest run test/client/{worker,link,profile}.test.ts`.
The new tests use the socket fixture and actual worker, attachment, frame
codec and terminal. They check the emitted packed frames, not a painted
canvas. For the scoped link an observation means EXITED, or the screen
action from a snapshot describing an exited session. A resume whose
description already says exited still has to process the stream. The
Lean link starts with one attached mount. Its Boolean records whether any
OPEN was issued. Detach ends this trace. No automatic reopen follows an
observed exit, even when the shared connection becomes available again.

For a live terminal, supply page activity separately from terminal focus.
Only a writable, active mount reports to the session. Neither reporting
nor a local repaint changes the live grid. This excludes applying a new
snapshot. The tests use a complete foreground/background pair: a bare WASM
snapshot without a server's initial defaults can render differently.

**Counterexample to matching local defaults.** On a visible focused
browser mount, let `colors()` return foreground `#dbccaa`, background
`#102030` and cursor `#234567`. Change only the background to
`rgb(13.5 22 60)` and call `terminal.report()`. Check that the worker
received a new profile without `bg`. The server replaces that missing
colour with `#282c34`; the worker sets only supplied colours. With no
program override a blank cell retains `#102030`, but the PTY receives
`rgb:2828/2c2c/3434` from OSC 11. A resize alone does not repair it.
An OSC 11 override masks the difference until OSC 111 resets it. A
fresh attachment gets the current server defaults. This is distinct
from omitting the whole profile. The model takes parsed colours:
`sameDefaults` requires equality after a reset, while `Observed.missing`
describes a setter that skips omitted colours. Neither proves a parser,
setter, query response or renderer.

### Web attachment traces

After `just wasm`, use the pinned Node and the same `out` directory
from the formal runner:

```bash
skill=.agents/skills/verify-clankermux-rust
PATH="$PWD/.evidence/verify-clankermux-rust/lean/bin:$PATH" LEAN_PATH="$out" \
  node "$skill/verify-web-attachment.mjs"
```

The [driver](verify-web-attachment.mjs) runs the real TypeScript
[attachment](../../../web/packages/clankermux/src/client/attachment.ts)
with the WASM engine. It supplies an empty terminal's snapshot to the
[Lean vectors](WebAttachmentVectors.lean). Compare the byte where the
screen action fires with [the requested timing](../../../spec/V2/Screen.lean).
Require one screen action on the packet completing READY or on
SNAPSHOT_READY, consistently for split snapshots and whole snapshots
after reopen. Both timings run the replay checks. A separate final
assertion flags stale evidence if the action moves to SNAPSHOT_READY.
**Counterexample:** like native, web currently emits the action when
READY completes, before SNAPSHOT_READY. An action is not a paint.

Try three stream frames with SNAPSHOT_END in each of four positions.
Vary one- and two-byte output, resize, exit, wrong offset and wrong
marker. Stop on the first error and collapse identical traces.
For each of 600 distinct traces, compare the returned actions,
screen text and dimensions, terminal identity, end state and resume
cursor. A failing held batch can already have changed the terminal
without returning its earlier actions. For successful streaming
traces also check resume, a new incarnation with a fresh snapshot,
and discarding the terminal on GAP.

Check the queue charge one byte below, at and above 4 MiB including
64 bytes per held frame. Check both running and exited snapshot
cuts with and without the final FINISH byte. Reverse the held list
or reject a frame at exact capacity in disposable TypeScript copies.
Each edit must fail the comparison. Restore and rerun.

These are bounded client calls on decoded frames with small cursors.
They do not prove TypeScript, receipt, scheduling, network recovery,
worker painting or integer precision beyond the JS safe range.

### Native and web snapshot steps

A reader can need more bytes than it returns. After a PAGE, the
[next known header](../../../spec/V2/SnapshotStep.lean) takes ten bytes.
Unless the native decoder must also read placements, the next step
starts at the **first** byte of that header. The web decoder skips
Kitty records, including image payloads and placements.

- Compare the absolute offsets `required` (buffer length) and `next`
  (the returned position). For either reader and any buffer, `cutAt`
  gives the result on every shorter prefix and `stable` rules out
  changing a successful step by appending bytes.
- [whenBuffered](SnapshotStepProof.lean) checks the translated native
  `step_end` on any prefix of a buffer with a known step. Supply
  the [same usize bounds](#native-snapshot-boundaries) on that prefix.
  [offeredPrefix](SnapshotStepProof.lean) derives the buffer from any
  prefix of a complete model transfer, dropping interleaved stream
  frames. [wireHeader](SnapshotTransferProof.lean) also serves the READY proof.
- `rebase` subtracts a dropped prefix from both positions for either
  reader. [afterPush](SnapshotStepProof.lean) uses absolute image
  positions: add all previously dropped bytes to both Source indices.
  In `retainedHeader`, dropping 21 bytes instead of 11 loses the
  FINISH header. The payload byte alone cannot complete the step.
- [offeredPush](SnapshotStepProof.lean) starts with the prior offered
  bytes minus that dropped prefix. Supply `next_record ≤ pos ≤ data.len()`.
  The translated push drops through `next_record` (not `pos`), subtracts
  that count from `pos`, resets `next_record` and appends the new chunk.
  [retained](../../../spec/V2/SnapshotStep.lean) identifies both the new
  buffer and the unread bytes. With [scanner room](#native-snapshot-boundaries),
  the translated scanner at zero agrees with the absolute cut shifted
  by the total dropped count. Ghostty's actual read position is an input.
- Check the two stores in [the decoder](../../../crates/ghostty-vt/src/snapshot.rs)
  after `check(result)?` in `ready` and after `step_next()?` in `next_page`.
  [readyStore](SnapshotStepProof.lean) writes the foreign read position.
  [buffered](ScopedStart.lean) supplies 20 there, the end of READY.
  [stepPush](SnapshotStepProof.lean) uses the same bytes and old
  `next_record` before and after the foreign call. Supply the new
  `pos` at or past the returned boundary. The store writes the scanner's
  end, even if `pos` is farther ahead. Use that result for a subsequent
  push, **if** one occurs. The store runs for either successful boolean
  result, before any budget restoration. The proof does not cover the
  call, its control flow, errors or `NeedMore`.
- Inspect [the adapter](Plain/FunsExternal.lean) to [Wire's drain
  model](Wire/FunsExternal.lean). For `Vec<u8>` and an in-bounds
  `..end`, the model gives the prefix and the suffix left once Rust
  immediately drops the unused drain. No leaked iterator, later use or
  element destructors are modeled. Require the resulting length to fit
  usize and allocation to succeed within Rust's capacity limits.
- The formal runner checks [the native scanner](verify-steps.rs) on
  [pairs of record tags and truncated payloads](SnapshotStepVectors.lean).
  For successful steps, set `pos` to the required boundary, store the
  scanner result, [push the rest](verify-steps.rs) and compare the rebased
  data, indices and next step. This simulates lookahead, not FFI reads.
  For the [web scanner](../../../web/packages/clankermux/src/engine/decoder.ts),
  use the pinned Node and the runner's **same** output directory:

```bash
set -o pipefail
skill=.agents/skills/verify-clankermux-rust
LEAN_PATH="$out" .evidence/verify-clankermux-rust/lean/bin/lean \
  -DwarningAsError=true --run "$skill/SnapshotStepVectors.lean" |
  node "$skill/verify-steps.mjs"
```

Each reader sees 25,228 prefixes, including empty and incomplete
headers, unknown tags and u32::MAX lengths. The web comparison is
bounded, not a TypeScript proof. In disposable copies, change the
web last known tag to 10, then separately let native step_end skip
image payloads. Require the respective comparisons to fail. Re-extract
native: `stepFrontier` must also fail. Restore and rerun.

In a scratch decoder, replace the store after `step_next()?` with
`let _ = end; let source = self.source_mut(); source.next_record = source.pos;`.
Keep `end` used so the Rust probe compiles with warnings denied.
Require the digest to reject the change. Allow just that edit in the
scratch adapter and re-extract. Require `stepPush` to fail, then run
the Rust comparison separately. On PAGE followed by FINISH the probe's
three-byte prefix shifts 11 and 21 to 14 and 24. Storing 24 loses the
header at 14. Separately reset `next_record` to zero at READY. Require
`readyStore` and the 20-byte probe to fail. Restore and rerun.

### Snapshot reader scrollback

Check the native [Decoder](../../../crates/ghostty-vt/src/snapshot.rs)
against the [finite budget rule](../../../spec/V2/RestoreBudget.lean).
The rule predicts a setter argument, not retained rows or physical memory.

- Read [opened, decoded and completed](ReaderBudget.lean) together.
  On a fresh decoder after adoption, a positive finite declaration
  triggers a baseline sample and a request for `usize::MAX` (unlimited).
  No declaration or zero skips both. Start counting only after success.
  For each successful step add the positive part of after minus before,
  saturating at `usize::MAX`. A rise needs room for one more count.
- With no rise, restore the declaration. Otherwise request the larger of
  that and baseline plus accumulated growth, capped at `usize::MAX - 1`.
  A declaration of 11, baseline 10 and samples 3→5, 500→1, 1→4 give 15.
  The jump to 500 contributes nothing. `interleaved` only cancels equal
  shifts of both samples, not arbitrary changes in engine memory use.
- `sample` follows the same decoder through adoption, a page and finish.
  It supplies a baseline of 10, then 500→502, then a final pre-sample of
  700. The requested limit rises from 11 to 12, not 700. This witnesses
  a path through the projection, not a trace produced by Ghostty.
- `page` distinguishes incomplete input, errors and finish. On the
  decoder's NO_VALUE, `next_page` stores the cursor and finished flag
  before propagating a restore error. `once` shows that restore consumes
  the declaration even on failure. `drained` propagates that error after
  the blocking loop; direct `into_terminal` ignores it. `transfer` also
  checks that replacement stops handoff before restore.

Review the [snapshot guard](snapshot.py) before the
[budget projection](reader_budget.py). Check the constructor fields,
READY after adoption, the loop before the `finish` tail, the raw decoder
call and both sample sites. Check the three pinned
[terminal methods](../../../crates/ghostty-vt/src/terminal.rs).
Supply the actual step boundary, replacement test, installed handles,
Ghostty result code and each call's getter or setter result. In particular
supply fresh samples on each step after conversion to `usize`, not the
previous step's final value. Rust pointer operations stay outside Lean.
The eight [result patterns](../../../crates/ghostty-vt/src/error.rs) use
equality guards because Lean cannot compile the generated signed patterns.
The projection exposes state after consuming methods for inspection only.
No proof of handle safety, engine behavior, loop progress, caller wiring
or agreement with the browser follows. The [web decoder](../../../web/packages/clankermux/src/engine/decoder.ts)
counts every returned page. With a declaration of 1, baseline 10 and
one 5→5 page, web would ask for 10 and native for 1. Whether the engine
produces such a trace is unchecked.

In a scratch copy change `after.saturating_sub(before)` to
`before.saturating_sub(after)`. Require the snapshot guard to stop, then
review only that pin and re-extract. `ReaderBudget.step` must fail.
Separately change the model cap to `ceiling - 2`; require `examples`
and, with conflicting model laws isolated, `finishedBudget` to fail.
Restore and rerun `check.sh` and
`cargo test -p ghostty-vt snapshot::tests::`.

### Request dispatch

Check [request](../../../crates/server/src/connection.rs), [dispatch](../../../crates/server/src/control.rs) and the [method catalog](../../../crates/proto/src/catalog.rs). [The projection](dispatch.py) keeps the typed sum and the selected handler operands, including the ID on paths that take it. Supply the object decoder's typed result or diagnostic on the actual input. Do not infer serde acceptance from the schema. The constructor closures are eta-expanded because Charon gives repeated parameter types the same constructor-instance name.

- [Admission](DispatchEntry.lean) uses the raw method and session before typed decode. [Branch selection](Dispatch.lean) checks all 21 variants. Distinguish missing signal or description lookups from handler failures. [Signals](DispatchSignal.lean) uses the Linux name table and observed OS outcomes. Reconstruct the unknown-signal and missing-session messages from the supplied name and session, not the projection's placeholder text. The proof checks their codes, not Rust formatting.
- [Immediate replies](DispatchReach.lean) use the connection's capped frame limit. Supply the same writer and queue history, encodings and TX result. The projection does not establish writer identity. The handler's visible state is supplied separately from incidental changes. A read-only conclusion requires the handler's own preservation result. [List and inspect](DispatchReadClass.lean) check a single page or reply on the projected trace, not a registry poststate. [Subscribe](DispatchRegistration.lean) checks the reply, replay and registration paths.
- [Read](DispatchRaw.lean) borrows the boxed result after `?` and coerces it to `&RawValue`. Check the Gate fields against the inspect request with `readArgs`; changing just the VT mapping to HTML must fail. Apply `readRoute` to the reflected dispatch in `Operation.complete`. Only success reaches `RawReply`; failure keeps the outer rejection ID. Apply `readSent` to the same offer’s `Sent` proof: wrapping the raw value in `some` gives the normalized writer result, not another send. For `readCoverage` and `readFailure`, supply [the checked call](ReadCall.lean), the same codec result, modeled body or error code and the measured raw length on success. The projection does not verify Arc lifetimes or raw serialization.
- [Claims](DispatchClaims.lean) and [deferred completion](DispatchDeferred.lean) keep the request ID separate from the cancellation target and registration generation. The projected locked finish body is generic over the error payload. The existing code-only use and the full code-and-message use share it. For Wait and Follow, `Operation.registeredCompletion` uses the registered claim and a supplied worker result with no intervening map change. A second finish cannot win. [Cancellation](DispatchClaims.lean) rejects the target before replying to the caller. Supply the live generation and its eligible method (Send requires an armed wait). This rejection is not a worker result. The worker's actual lock, claim and result handoff are not proved. `Operation.later` starts at the supplied finish inputs and checks the terminal offer only for a matching generation.

Test the source guards separately from the projections. Swapping Read and Tail writers or removing the Read borrow must fail even after reviewing the dispatch digest. In scratch gate.rs, replace Read’s `RawReply` with `Reply`. Re-extract and require `Operation.readRoute` to fail. After refreshing only the scratch hashes, duplicating a denial, removing its return or inserting an extra reply before the Follow worker must still stop extraction. Remapping ID zero to one between parsing and dispatch must reach Lean and break `Operation.interpreted`. [Operation.path](DispatchEntry.lean) compares the access error's [rejection literal](../../../crates/server/src/connection.rs) to the [modeled message](../../../spec/V2/Dispatch.lean).

In a scratch copy, make the worker call `registry.follow(proto::FollowParams { after: 0, ..p })`. The [command round trip](../../../crates/clankermux/tests/cli.rs) must fail for a nonzero cursor. After reviewing and refreshing the scratch guards, require the Follow case of `Operation.branches` to fail on the extracted operand.

[Compare outcomes with discovery](CallErrors.lean) by method and [failure origin](../../../spec/V2/CallErrors.lean). `Operation.calls` connects the translated permission check, parser and dispatch arms. Supply the typed decoder result and access bounds from [admission](DispatchEntry.lean). For an invoked handler, check the error alternatives or the encoded result shape required by `handlerEvidence`. For a known, permitted and parsed call, `Operation.issued` exposes the invoked handler, the modeled action and its immediate body under that evidence. Do not grant the same assumptions to lookup errors, which dispatch constructs itself. A deferred, page or subscription action is not its final response. For `Operation.describe`, supply agreement between the observed lookup and known names. The proof checks the selected value and the model's definition names, not the contents of the Rust catalog.

`Operation.replyCoverage` assumes a valid result plus the encoded lengths from [the writer check](Budget.lean). A successful handler can still produce an unlisted `limit_exceeded`. Scoped permission checks can also produce `read_only` for methods whose minimum access is watch. [The reverse check](../../../spec/V2/CallErrors.lean) finds a modeled source for every advertised code except `internal` on `tail`. Keep the advertised lists fixed and delete the modeled source of `signal_failed` on Signal or `cancelled` on Wait. Each deletion must break `listedSource`. This is not a reachability proof or a check that every handler stays within its assumed alternatives.

Run `cargo test -p server --test dispatch` after `spec/check.sh`. [The test](../../../crates/server/tests/dispatch.rs) checks the catalog against WELCOME, each named description, malformed params and [one invocation per method](../../../spec/DiscoveryExport.lean) on an empty server without a log directory. It also compares full and named `describe` under an 8 KiB limit. In separate scratch copies change the unknown description error to `read_only` and the writer comparison to reject replies exactly at the limit. After checking the guards, re-extract Gate and require `Operation.branches` and `Budget.reply` to fail respectively. Changing only the code for `run` without a log directory to `internal` stays within the listed alternatives but must fail the invocation test.

### Parameter visitors and writer calls

Run this skill for changes to proto derives, locked Serde dependencies, release features or the projections under [Codec](Codec/check.sh). Start with [the parameter laws](../../../spec/V2/Param.lean). For example, a cancel request with ID 7 and params `{"id":9}` targets 9 and answers 7. A null target is invalid. For describe, absence and null both mean all methods. For tail and record, check the session, the unsigned offset and the optional byte count before applying any server limits.

- Compare [the projection](Codec/codec.py) with `expanded.rs`, the locked libraries and `selected.rs` in the check directory. Follow each `visit_str`, `visit_map`, field read and writer call. The projection specializes Serde traits, replaces diagnostics with failure classes and drops unobserved payloads. Charon and Aeneas cannot translate the full recursive Serde path. The proofs check the translated specializations, not equivalence of that transformation.
- Start with ordered map members **after** forming a JSON value. Supply the [representation](CodecMember.lean) and keys whose UTF-8 lengths fit u32. The number model distinguishes negative signed, nonnegative unsigned and floating-point inputs. It does not prove parsing of number tokens. Repeated fields exercise the visitors directly. Nested duplicates may already have collapsed before this step. [The feature check](Codec/inputs.py) verifies the [release build command](../../../.github/workflows/release.yml) and inspects Cargo's unit graph for each target. It assumes the workflow invokes Cargo directly without extra flags or environment overrides that change the projection. Only the two host expansions are compared. Their derives must match, but their JSON parsers need not agree: the release features enable `raw_value`, which changes how a reserved wrapper becomes a value.
- [The shared single-field rule](CodecSingle.lean) checks both cancel and describe. [The window rule](CodecWindowCore.lean) checks both tail and record loops. The [iterator and sink](Codec/FunsExternal.lean) supply a sequential iterator and successful structural writes. [Producer.wrap](CodecExample.lean) checks the reply envelope given the child encoder's result. Use [the result proofs](CodecResult.lean) for the empty object, the run result, tail offsets and the omission of a false truncation flag. Check the translated Boolean negation and the u64 sink. `Producer.offer` and `Producer.errorFrame` follow a reply or error through size replacement, including errors without IDs. Supply the encoded lengths and match the error codes across the writer and codec extractions. This is not a proof of escaping, bytes, allocation or encoder failures.
- For stop, inspect, end, remove, list, signal, label, subscribe, detach and follow, [compare the slot model](../../../spec/V2/ParamFlat.lean) with [the actual visitors](CodecFlat.lean). `V2.Param.flatCoverage` checks that these are exactly the methods with the seven named parameter shapes, without repeats. A missing optional field and a null both yield `None`. Duplicate visitor entries fail, but a JSON value can collapse repeated names before the visit. Reverse the member order and try two different timeout and byte limits. A renamed input key should fail [the source guard](Codec/codec.py) and its visitor proof on a disposable extraction with refreshed fingerprints.
- [Codec.Flat.parsed](CodecFields.lean) checks the selected typed field, caller ID and projected operand from the same represented entries. Keep those entries: the operand alone cannot distinguish null from false. It neither chooses diagnostic text nor checks handler semantics such as subscription pairing or signal recognition.
- For admitted requests, [Codec.issued and Codec.invalid](CodecIssued.lean) connect decoding to dispatch, pending cancellation and [writer attempts](CodecWriter.lean). Supply encoded lengths, diagnostics and the unrelated handler observations. [Named selection](CodecNamed.lean) uses [the catalog predicate](Codec/catalog.py) with first-match traversal, bounded strings, the expected set of names and supplied result shapes. Schema construction, the description body encoder, timing and delivery remain outside these claims.

In separate scratch copies rename the cancel key on input, change the reply ID key on output, rename the tail offset or allow a summary to match a method name. Require the source guards to fail. After reviewing and refreshing only the affected scratch digests, compare the real Rust results, re-extract and require the corresponding single-field, reply, window or predicate proof to fail.

### Channel reuse and connection replacement

Use the [channel rules](../../../spec/V2/Channels.lean) to distinguish a frame channel on one connection from an attachment ID on the server. Index a successful OPEN by its global reservation position, including earlier failures that reserved an ID. Server and connection occurrences are history indices, not new wire fields. The same frame channel can host successive attachments. Compare `reopen` with `rollover` for the limit on public ID uniqueness.

- Check [the table](ChannelTable.lean) at removal, restoration, collection and insertion. Use any enumeration of distinct map keys. The [adapter](opening.py) passes the nonmutating retention predicate a shared handle; Aeneas expects the mutable closure to return a different product. The [library model](Gate/FunsExternal.lean) runs the translated predicate once per supplied row. Compare by key, not hash iteration order.
- [Reservation](ChannelReserve.lean) removes the old row before checking it. If the mailbox accepts an end request on an open channel, restore the row. On refusal, request a direct error and leave the slot empty. For ending or finished handles, give [the caller](ChannelRoute.lean) a separate observation of join completion. While waiting, the model stops before collection and admission. Collection drops only finished rows.
- [Routing](ChannelRoute.lean) takes the decoded input from a supplied decoder. [Installation](ChannelInstall.lean) starts from a successful admission and checks reservation, registration, handle creation and insertion. These are separate steps, not a trace of successive OPEN frames. See the lookup and capacity assumptions under [opening an attachment](#opening-an-attachment). Join progress and changes to task, atomic or weak-reference observations between calls are outside the proof.
- Compare the registration and created handle with [the table entry](Offer.lean). [Slots.installedClose](ChannelFinish.lean) checks the ID and sender token selected by CLOSE on a live slot. Finished or ending handles yield no target. Other keys keep their prior targets. [Slots.closeTarget](ChannelTable.lean) checks lookup by channel, independently of [write permission](ChannelReuse.lean). Equal IDs need not mean equal senders. The model does not establish mailbox identity or delivery.
- [Slots.reset](Replacement.lean) checks the new carrier's access, empty channel table and unset subscription flag. Interact cannot send without a local writable handle. For `Slots.restart`, supply separate pending maps. The default and disconnect clear are separate calls.
- [Ticket.owners](Ownership.lean) checks the [pending references](pending.py) passed to registration, cancellation, disconnect and completion. Compare both paths after a queued send: refusal uses the captured reference and a successful write with a wait clones it again. Wait and follow use the worker clone directly. Supply one owner token per allocation. The model preserves this token through clone and successful lock, separately from the locked contents. [Ticket.independent](Ownership.lean) uses distinct owners with the same first registration. After clearing the old map only the new owner can answer, even with identical IDs and serials. This does not prove allocation freshness, lock acquisition or task termination.

To reproduce the mutable predicate mismatch, set `predicate = retain` in a disposable copy of [opening.py](opening.py) and run `.agents/skills/verify-clankermux-rust/check.sh` from that checkout. Expect Gate compilation to report that the closure returns a Boolean and a handle instead of a Boolean, and that the model lacks `HashMap.retain`.

In a scratch `gate.rs` return the handle ID in place of the sender token. Separately, give `owners::Endpoint` a second pending reference and pass that reference to the follow worker. Re-extract Gate. Require `Slots.closeTarget` and `Ticket.owners` to fail respectively, even if `Rendezvous.close` and `Ticket.resolve` still pass.

In disposable copies of [Connection::open](../../../crates/server/src/connection.rs), skip the join, invert the retention test or restore or insert under the next channel. Expect the gate guard to reject each edit. In separate disposable projections change only the retention comparison or the insert key, then re-extract Gate. Expect `Slots.keep` or `Slots.put` to fail.

### Opening an attachment

An occupied channel wins even over shutdown. The connection tries to end the old attachment, restoring its handle if the mailbox accepts the error. An ending or finished channel waits for the old task instead. [The model](../../../spec/V2/Opening.lean) starts with the observed slot. [OpenProof.routed](Process.lean) ties that slot, the payload and channel to an OPEN forwarded on an established connection. Supply a decoder for the payload. The adapter guards the order across extracted spans; it does not translate the connection’s async body as a unit. A free or joined slot goes through the stop check, decoding, scope, size, lookup and engine check. A watch connection forces read-only. There is no second stop check in [attach::open](../../../crates/server/src/attach.rs).

- [OpenProof.reservation](Process.lean) checks which attempts reach the ID counter. [The adapter](opening.py) observes the reservation and capacity test in source order. A full session and a future marker both consume IDs. [RegistryIds](RegistryIds.lean) uses the [counter expression](registry_ids.py) twice: the atomic model returns the old value, and a recorder observes the increment and ordering. Supply the ordinal in a single process's atomic modification order, not the order in which tasks finish. [Nonreuse](../../../spec/V2/RegistryIds.lean) requires fewer than 2⁶⁴ increments between the two reservations. The ID wraps through zero back to one. It is neither the frame channel nor a permanent identity.
- [OpenProof.joined](Inbound.lean) uses the stored HELLO, incarnation and limits. It checks the registry lookup, admission, metadata row, sender token, opening event and initial task and handle. The final match records the insertion or error arguments, not the channel table update or writer result. Supply a keyed registry, the same session behind both observations, an available vector slot, timestamp and a fresh channel token for the close sender. A token stands for the sender at registration, not a future successful weak upgrade. The ended and completed bits can already differ when a caller sees the handle. [Client text](Registration.lean) replaces control characters before truncating each string to 32 UTF-8 bytes. The [printable bridge](CleanBridge.lean) uses the translated implementation. Running comes from the session view. Profile and viewport observations record call arguments, not the result of changing the terminal.
- [A successful OPEN](OpeningExample.lean) starts with the default limits and counter, accepts HELLO, and routes `{"session":"a"}` on channel 7. With the decoded request supplied, registration adds viewer 1 to the parked session and records its opening event. The handle carries sender token 29. The check ends at the insertion request.
- [OpenProof.resumeLater](Accepted.lean) starts with the offered cursor and follows stream writes before the later selection. Supply a reachable initial stream and the growth trace on that same live terminal. A [parked session](Offer.lean) falls back to capture. For a coherent parked read, [Beginning.parked](Beginning.lean) carries the completed bit from the reset and read into the transfer. [Beginning.handoff](Beginning.lean) checks the cursor assignment and ATTACHED value for a coherent snapshot with READY, including its payload length. Supply the capture and [transfer bounds](#snapshot-transfer); the theorem does not run the wait or produce the snapshot.
- [ActivationProof.served](ActivationProof.lean) checks the finished-store decision and send attempts for a completed pull. [ActivationProof.deferred](Publish.lean) carries the completed bit, cursor and charge into the next chunk. A completed pull sends without the store while the snapshot is pending. The final chunk requests a Release store if that bit is set. A supplied cursor can be retained without being genuine. Use the [finality laws](../../../spec/V2/Activation.lean) with their alignment premises, not just a matching marker number.

[The task observer](Activation.py) records a Release store as an attempt, not visibility to another thread. Assume faithful lock observations, successful allocation, strings and slices within the stated bounds and value-preserving Arc operations. Slot cleanup, completion of a join, the result of decoding, engine identity, scheduling, event delivery, clock formatting and mailbox availability are inputs or outside these proofs. Changed [connection](../../../crates/server/src/connection.rs), attachment or [session](../../../crates/server/src/session.rs) code requires reviewing the adapter cuts as well as the source digests.

In disposable source copies swap the lookup and size checks or the capacity and marker checks. The extraction guards must reject both swaps. Separately mutate the generated Rust: allow a wrong engine, change both copies of the atomic increment in registry_ids.rs, send an error on channel zero or replace the task ID with the frame channel in activation.rs. Require a changed observation and a failed proof after fresh translation.

### Serving an attachment

At 256 KiB queued, the writer can still admit a pull. One byte more makes the attachment wait for drain or closure. A close already in the mailbox takes priority over the queue check. With a free writer and a pending snapshot, 65,536 bytes of live credit force a history chunk before the next pull.

Compare [the rules](../../../spec/V2/Serve.lean) with [the extracted branches](WriterServe.py) and [Task::serve](../../../crates/server/src/attach.rs). The adapter records the branch, arguments and wait set. It splits at the asynchronous calls. The proof supplies a winner among enabled signals; it does not assign a priority to ready arms. Supply lock observations from the same task, channel and session, the writer count at the check, closing and receiver bits at the subsequent send check, and nanoseconds from one epoch. Error checks compare codes, not message text.

Give both translated branches the writer flags as pure inputs even where Rust ignores them. This checks that pressure cannot override a queued close and that a closed writer only changes the result after a send. Rust does not perform the unused reads.

- [Dispatch](Preflight.lean) checks writer pressure and cursor loss. For retained cursors it checks the frame capacity subtraction, stream offset, marker peek and deadline. Supply a frame cap of at least eight bytes. A pending marker or an input offset inside the unread range bypasses coalescing. For `echo`, supply a successful nonempty enqueue and an unchanged input offset at the later observation. The stream and the queue expose separate views of the same live session. The check does not prove that input caused the next output. [The batch](Backedge.lean) needs a genuine cursor, a frame cap above eight bytes and the stated integer and vector bounds. The join uses the immutable stream at that lock observation; computing the same end and peek twice is not a second live read.
- [An admitted turn](Together.lean) carries the cursor and completion bit from the fresh live batch into the history decision. [At an exited cut](Threshold.lean), an empty batch sets completion before the final chunk requests a Release store. A nonempty batch that uses the exact live budget forces history on the next eligible turn. [After refusal](Closed.lean) the writer can still drain an earlier accepted item. These steps do not guarantee progress.
- [Gap recovery](WriterRecovery.lean) requires matching handles and session IDs. Supply a live stream that grows by translated writes, an image and the [capture](#snapshot-capture) and [transfer](#snapshot-transfer) bounds. GAP takes the old offset and the new cut. ATTACHED uses the same channel and cut. The adapter guards this call order. A second GAP observed by an eligible pull while the replacement is pending yields TooSlow. The final history chunk can clear the replacement before a pull sees another loss.
- [An interruption before READY](Pause.lean) can leave a prefix of attempted bytes. For replacement, `observedPrefix` checks any prefix of the projected attempts before DONE, including GAP. `distinctHandles` checks a model premise: different tokens cannot name the same observation. Matching tokens do not prove pointer identity. Attempted frames do not imply enqueue or delivery.

In disposable generated Rust, test a queued close under pressure and a second gap with the closed flag set. Move the drain check before the close match or the closed check before the pull match. Separately change the history threshold in `before_pull` from `>=` to `>`, invert the forced-loss branch in `after_pull` or replace the GAP starting offset with the new cut. Require a changed observation and a proof failure after fresh translation.

### Snapshot capture

A retry can see a different screen. [The model](../../../spec/V2/SnapshotCapture.lean) ties a successful cut to its last observation, not the first attempt. In `retryExample` a terminal grows one column and exits between attempts. An encode can succeed at the deadline. Only a tracking-limit error before five seconds calls for another attempt.

- Review [the adapter](SnapshotCapture.py) against [session.rs](../../../crates/server/src/session.rs), [bootstrap](../../../crates/server/src/attach.rs), [terminal setup](../../../crates/server/src/registry.rs) and [the error type](../../../crates/ghostty-vt/src/error.rs) before changing a digest. [The scanner adapter](snapshot.py) also guards the Rust [encoder](../../../crates/ghostty-vt/src/snapshot.rs). [SnapshotCapture.limits](SnapshotCapture.lean) checks the two byte limits passed to the terminal, not whether the setters or tracking succeed.
- Supply the result of `check`, output buffer, capacity, ordered nanosecond readings and exact deadline. `onFailure` follows the translated InvalidValue → LimitExceeded conversion and checks one failure: reject or allow a later run for that ID. `noLive` covers loss of the live session. The model does not establish when the engine returns either error, that a wait ends, or how cancellation races a wake.
- `requested` uses [the translated cache](RecentProof.lean), including the Rust callback on a hit and after insertion. Require a bounded queue, no newer revision for this ID, and matching entries that encode the screen at its current dimensions. A hit reuses bytes but reads current metadata. A miss takes a new observation of the cache at insertion. Other sessions may insert or evict between locks. Use `otherSession` and `discard` to preserve freshness across those operations. Both paths need a reachable stream and the [session view](PagesObservation.lean) at capture.
- `invalidate` checks the revision update on output, resize, profile and end, then a cache miss. Allow room for the increment. These are the updates on paths that reach them, not proof that every change reaches one. Require stable session identity and snapshot content between increments. The initial cache is empty. Assume successful allocation, value-preserving Arc operations and faithful lock observations.
- A park read checks that the session is still parked, not that the generation is unchanged. `parkImage` needs matching file contents and metadata. File I/O, the terminal engine and its encoding relation remain external.
- [The handoff](SnapshotCaptureTransfer.lean) uses the captured bytes and cursor, not the previous task cursor. It checks the [READY scan](#snapshot-transfer), Internal on a missing boundary and the advertisement and payload of a complete transfer. It installs the captured cursor in the transfer model. It does not verify the assignment in `send_attached`, enqueue, delivery or live progress.

In disposable copies, change the retry comparison to include equality, use milliseconds for the window, remove the InvalidValue conversion or ignore the hit. Also try a stale revision, a skipped increment, a zero cursor and an inverted parked recheck. Require a source guard to reject each edit. Mutate the projected Rust separately and require fresh translation to break the relevant proof.

### From OPEN through the first pull

[WriterServeProof.captured](Captured.lean) starts with a successful offer and activation, not proof of permission. Supply observations of the same live session and viewer, a reachable stream, its intervening writes, a failed or absent resume and a coherent image with a complete READY. The proof follows the cursor assigned by [send_attached](Beginning.lean) and the bytes through READY. Viewer membership is checked at capture. The later page supplies the exit stamp, stream and viewers.

For the [first turn](Together.lean), the close mailbox must report empty, the cut must still be retained and the matching writer must be at or below high water. Supply the [scan and transfer bounds](#snapshot-transfer), a frame cap above eight bytes and room for the batch vector. Both the later byte count and the cut offset plus 65,536 must fit in u64. The fresh pull starts at the installed cut. The chunk and Release results describe what the call does if reached. A disconnected writer can stop the task first.

[The exited example](CapturedExample.lean) starts earlier. It uses [the same HELLO and OPEN](OpeningExample.lean) as the parked example, with the decoded request supplied. The registry now contains an exited live terminal. The checked permission, capacity, registration, event and initial task use that same target.

For any supplied epoch, start the registry at ticket 0. [The installation](CapturedExample.lean) for channel 7 and viewer 1 uses the registered session. Registration, the new handle and the CLOSE lookup on the installed table agree on ID 1 and sender token 29. The epoch labels this execution. The public ID alone cannot establish the ticket after wraparound.

Viewer 1 sees a cut at offset 0, marker 1. ATTACHED advertises 21 bytes. READY ends at 20. An empty pull marks completion without publishing it. The idle branch attempts byte 42 and END, and the final chunk requests a Release store. The bytes are synthetic, not an engine fixture. The store and frame attempts are separate observations. This does not prove their relative order, decoding, lock identity, visibility or delivery.

Change the expected installed marker to zero, READY to 19 or the final payload byte to 43 in separate copies of the example. These failures check the witness. For the Rust comparison, use a disposable generated `transfer.rs`: omit END or change the READY tag to SNAPSHOT. Require changed frame attempts and a proof failure after fresh translation.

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

Compare [the slices](SnapshotTransfer.py) with [bootstrap, serve, pull and send_snapshot_chunk](../../../crates/server/src/attach.rs) and inspect transfer.rs. The initial loop omits the high-water wait, so use only a prefix if interrupted. The observer records typed arguments before encoding, using a mutable writer. It renames `done` to avoid a generated name collision, leaves `note_finished` opaque and imports the actual scanner from Plain. It assumes [immutable Arc dereference](Library.lean), [Option writeback](Library.lean), [ordered slice iteration and nanosecond clock arithmetic](SnapshotTransfer/FunsExternal.lean). The slice uses std’s Instant for Tokio’s wrapped Instant. Require scanner room, positive frame size, representable time addition, image length plus the capped chunk fitting usize, and space for the existing observer prefix plus image length plus three frames.

The task starts at the supplied cut. For an eligible live turn at a genuine cursor, `liveBatch` joins [the stream proof](#exact-replay-from-a-genuine-cursor) to the transfer at the same channel, frame limit and cursor. The actual remaining budget plus output payload length equals 65,536. This supplies a live step of `Served`; that relation also allows externally supplied batches with matching credit. Neither the choice of turn nor control precedence, capture, ATTACHED serialization, queue behavior, cancellation, delivery or display follows.

To challenge the split in a disposable checkout, change `sent: ready` to `sent: ready - 1` in bootstrap. The first history frame would repeat byte 19 in the example. Expect the earlier [context guard](turn.py) to reject the edit. To isolate the proof, run a disposable copy of [check.sh](check.sh) with the original Rust sources. Insert the mutation of `$out/attach.rs` immediately before `mkdir SnapshotTransfer` in that copy. This gives [the slice](SnapshotTransfer.py) the changed bootstrap in a fresh output directory without changing the earlier extractions. Require `start` to fail. Restore the clean sources and rerun the full check. Rebootstrap starts a new attempt, not a requirement to finish the old one.

### Signals and managed command cleanup

For `end` and `signal`, compare [dispatch and send_signal](../../../crates/server/src/control.rs)
with [the request proof](Signals.lean). Run [the extractor](signals.py) on the copied
sources. Review the generated `signals.rs` beside [pty.rs](../../../crates/server/src/pty.rs)
and [the supervisor](../../../crates/server/src/registry/runner.rs).

- [The table](../../../spec/V2/Signals.lean) takes an optional single `SIG` prefix.
  Check both directions against compiled Linux x86-64 libc constants. The Darwin table
  has a model round trip, not an extracted constant check. The [external operations](Signals/FunsExternal.lean)
  model rustix PID conversion, HUP, TERM, KILL and named signals for the listed Linux
  numbers. For an unknown name, check `invalid_request` priority and no signal attempts.
  Check [control.rs](../../../crates/server/src/control.rs) for the order of lookup.
  For a recognized signal, compare the slot lookup and locked running check with the
  eligibility rule. A running terminal can have no PID. Supply its group and path.
- Compare the entire ordered attempt list and result code, not just eventual success.
  The protocol uses group existence. The implementation tries holders after **any**
  group failure. [routeWhen](Signals.lean) proves exactly when the traces agree:
  existence matches group success, or there are no valid holders. To see the gap,
  supply an existing group 71 that rejects HUP and one holder 99 that accepts it.
  The model expects a failed group attempt. Rust attempts both and reports success.
  This is an observation-level counterexample, not a claim that a particular OS denied
  the call. The success bits do not distinguish EPERM from ESRCH. In contrast,
  [holderAccepted](Signals.lean) takes group 71 as absent and checks a successful
  dispatch to holder 99 after the failed group attempt. [hangup](SignalTurn.lean) carries the stopping reason and the HUP arguments
  from the close step to the same dispatcher, using supplied group and path lookups.
- [Holder selection](Signals/Holders.lean) checks Linux directory and descriptor
  filters and the Darwin branches for capacity, complete entries, vnode kind and
  exact path. Supply the entry name and result of following its path separately.
  For Darwin supply buffer contents and syscall counts. Check both the allocation
  count and truncation at the returned byte count. The external model handles the iterator plumbing,
  paths and conversions. It does not verify kernel data, ABI layout, memory safety,
  process identity or delivery. Use PID and descriptor widths 4 and 8 for Darwin.
- [completed](SignalTurn.lean) follows the selected supervisor branch to the final
  exit and the managed reader's publication calls. [The prelude](ChildProof.lean)
  checks the cast and conversion of the supplied child ID. Require a PID from
  1 to 2147483647. Missing and zero IDs panic in the model. Do not infer release
  behavior for negative raw PIDs from rustix’s debug assertion. Check each
  command signal’s group traversal at the PID snapshot supplied for that call. The leader
  comes first. Repeated groups remain repeated. Assume nonnegative enumerated PIDs.
  Supply the selected wait or cancellation arm, timeout outcome and any later wait.
  Check the five-second duration and cleanup KILL, not elapsed time, successful
  termination or that the child task ever returns. Translating the original
  `supervise` future stops at the Charon output type check.

In separate disposable inputs invert the group-success branch, select only the
leader group inside the additional-group loop, or shorten `STOP_AFTER`. Regenerate
the slices and compare the changed functions. Expect failures in `route`,
`groupStep` or `supervisor`. Change the Darwin allocation divisor independently of
the truncation divisor. Read a link by entry name rather than by path. Replace
the leader ID before casting. Expect `darwinHolders`, `links` and `leader` to fail
respectively. Restore and rerun.

### Child status and timestamps

After the leader exits, a descendant can still write to the PTY. Compare [terminal](../../../crates/server/src/registry.rs), [Output::wait](../../../crates/server/src/registry/runner.rs) and [Session::end and to_proto](../../../crates/server/src/session.rs) with [child.rs extraction](child.py).

- [ChildProof.history](ChildProof.lean) follows a successful terminal launch through a completed create drain. Read the initial PID, then a running session without PID, exit or exit time after the locked clear. Ending it preserves the creation time and exposes the finish stamp and actual completion exit. The clear also preserves the process group. A missing ID at launch panics in the translation.
- Supply the two clock readings, a Unix wait observation, one handle and a drain under [the output bounds](#command-and-terminal-output). Assume successful locks, a live body, the same session at each step and [valid page inputs](#session-pages-and-metadata). The adapter projects the initializer, locked write and two end assignments, not the surrounding tasks. The proof checks what an inspection at each cut would return. It does not establish process liveness at delivery, that an intermediate inspection happens or that the reader finishes.
- Check the actual result of the signal conversion in both the final callback and the page. [The reporting rule](../../../spec/V2/ChildClock.lean) requires the original code or symbolic name. On Linux x86-64 the proof covers names in the signal table. A wait error or missing code and signal produces code −1, not evidence of a reaped status. To see a counterexample to naming, create a kept session running Python with `import os,signal; os.kill(os.getpid(),signal.SIGPWR)`. Inspect after exit: `signal` is `"30"`, not a name.
- [Clock observations](Child/TypesExternal.lean) supply the Jiff timestamp at each guarded `Timestamp::now()`. The [external model](Child/FunsExternal.lean) passes the reading to an arbitrary display function. The formatter argument itself carries no text. Check the Jiff Display instance in Child/Funs.lean. The proof checks forwarding and storage, not the OS clock, accurate conversion, monotonicity, a valid restored file or formatter correctness. Jiff reads system time, not the scheduling instant. Out-of-range system time can panic, and negative years print with a sign and six digits.
- [The UTC parser](../../../spec/V2/ChildClock.lean) checks the four-digit Gregorian date, time through 59 seconds, optional decimal fraction and Z. It describes a sufficient RFC 3339 subset, not a receiver rule. The rendering law recovers the fields through seconds and checks fraction syntax. [The probe](verify-child.rs) checks a live sample and compares Jiff with [Lean vectors](ChildVectors.lean): January 2 in years 0000–9999 and 11 nanosecond values at each month end in 1900, 2000, 2024 and 9998. To try translating Display, add `--include jiff::timestamp::_::fmt` to the Child extraction. Aeneas rejects the mutable borrow in Jiff 1.1.1 timestamp.rs:2353.

In separate disposable inputs store PID zero, retain a PID after wait, replace either timestamp with an empty string after calling `now`, or save code zero after cloning the actual exit. Check the digest first. Review the changed slices, update only the scratch digest, and repeat the Child block. Expect `spawn`, `cleared` or `finished` to fail. Remove the trailing Z from the clock result and run the probe separately. Restore and rerun.

### Assumptions

The protocol promises at least the configured byte tail. The proof checks the stronger rule used by Stream and the Rust oracle. Each operation is one exclusive call. Success means the extracted model returns `ok` with checked arithmetic. This excludes failures and wrapping release executions. Extraction uses Charon 0.1.322, [Aeneas 2e3d448](https://github.com/AeneasVerif/aeneas/releases/tag/nightly-2026.11.23-2e3d448) and Lean 4.36.0. It uses Rust nightly-2026-09-17 with rustc-dev and ignores the workspace minimum Rust version only for this build.

Trust the translation and review the handwritten [deque type](Model/TypesExternal.lean) and [operations](Model/FunsExternal.lean). Lists model successful queue operations, prefix drain and slice extension, not allocation. For `as_slices` we trust that the two pieces concatenate in order. The model uses a prefix and remainder. Writers preserve a placeholder split, not the physical layout. Check that no writer has started inspecting the split. The read theorem varies it independently after every history, so it also covers layouts those writers never produce.

The deque model checks that the predicate succeeds and gives a prefix of true results followed by false results. It rejects a false followed by a true instead of guessing how Rust searches unordered data. Rust can probe in any order, so require `seqPredicate` for the actual closure passed to `partition_point`. For `range(start..)` the model checks the index and represents the iterator by its ordered suffix. It trusts the library contracts, not a particular search algorithm or iterator layout.

For the finite deque iterator, `next` yields the head and tail. A peek, including the coalescing peek before the loop, preserves the logical suffix. On a false predicate `next_if` keeps that suffix too. This assumes a stable deque, not an arbitrary iterator with side effects. Aeneas filters trait fields absent from its iterator model. Check that the generated code still calls the modeled peekable operations with the concrete deque iterator, and that the [external definitions](Model/FunsExternal.lean) evaluate the supplied closures.

Log uses a separate Rust crate name (`logcheck`) and scopes its file and formatting models to that crate. [Its type imports](Log/TypesExternal.lean) load Model before Lean assigns names to generated discriminant instances. [Gate](Gate/TypesExternal.lean) follows Status. Keep the joint import check: isolated proofs alone miss collisions.

Inspect the [derived copies](../../../crates/proto/src/message.rs) in both Model/Funs.lean and Log/Funs.lean. Check that `Task.pull_loop.body` and the closure in `progress` call the translated `Exit` clone. Only [the frame observer](entry.rs) also clones `Exited`; this is not serialization. [Library.lean](Library.lean) assumes a successful string copy preserves the signal text. Allocation failure is outside the model. The translated clones use Aeneas’s bind, so the `exitCopies` audit now includes Classical.choice.

The extracted `index` uses Aeneas’s checked u64-to-usize conversion. Its `expect` ignores the error formatter, modeled with the unit formatter. The proof establishes that in-range reads need no error path. Check that `Stream.read` still uses the extracted option branch and passes both pieces to concatenation. The model borrows the supplied slices and joins their bytes in order if the length fits usize. It trusts deque lookup by logical index, copying a byte unchanged and propagating an absent value as `None`. These contracts cover the calls here, not arbitrary clone implementations.

Apply the write bounds at every step. The proofs don't establish that callers enforce them or that memory is available. Page context alone doesn't check the tail filter. For a real reconnect use [attach-resume](../verify-clankermux/features/attachments.md).

### PTY query answers

[Queries](../../../spec/V2/Queries.lean) specifies the source of each answer.
The [table](../../../spec/V2/queries.json) uses those choices and default
colours. It doesn't generate or verify Ghostty's escape sequences.

[QueryProof](QueryProof.lean) checks the server's handler methods, the
scheme number and the size struct passed back to Ghostty. [query.py](query.py)
extracts the struct expression without the pointer write. It names the
`NonZeroU32::get` calls and treats the stored number as the return value.
Supply the server's current handler fields, not a client terminal's colours.
[The colour rules](../../../spec/V2/Colors.lean) distinguish profile defaults
from effective OSC replies. A program override survives a profile change.
Reset one colour and check that the others stay overridden. Check the scheme
separately, including the direct query with mode 2031 off. The Lean rules
do not verify how Ghostty applies defaults or processes OSC commands.

The Rust luminance comparison is an input to the extraction.
[QueryVectors](QueryVectors.lean) exports the three additive contributions
for each channel value and the threshold. `V2.Queries.separate` checks
that comparing their sum with the strict threshold gives `belowHalf`.
Invert that comparison in Lean only and require the proof to fail.
The high branch takes the integer
fifth root of the scaled twelfth power. Each channel rounds down by less
than one part in a trillion, so the weighted sum can fall short by less
than 10,000 units. [verify-colors](verify-colors.rs) checks that no value
below half is that close and compares all 16,777,216 RGB decisions to the
unchanged Rust functions on the build host. This is an exhaustive check
there, not a floating-point proof.

Given one callback and a buffer with room, `callbacks` joins the exact
appended bytes to the answer branch of `flush_effects`. It stops before
notice processing. Empty buffers make no attempt. Nonempty ones go to
[InputProof.bridge](InputProof.lean) with no completion sender. Supply the
same observed input port and sender outcome. The trace records the rejected
message at the warning site, not log delivery. Registration, pointers,
Ghostty, PTY writes and client effects remain outside these theorems.

### Profile application

[PaletteProof](PaletteProof.lean) checks the three `set_color` calls in
`Session::set_profile` in order, including ignored return values. The
[adapter](palette.py) keeps the actual loop, `Profile` fields and mode
check. It removes the session ID clone used only for logging. Supply
strings within the library bound, parsing by string bytes, revision room
and the same luminance comparison as for [queries](#pty-query-answers).
The effect projection keeps the other handler fields fixed and calls
the extracted before and after selectors.

[ProfileTurn](ProfileTurn.lean) compares those calls against
[the profile rules](../../../spec/V2/Palette.lean). The engine supplies
color-call results and mode reads. Check the translated request against
`V2.Queries.notify`: only a change to a known answer with mode 2031 on
requires an attempt.

[ProfileReport](ProfileReport.lean) starts with a live, unexited session
and fresh size and profile traces. Replay the profile observed by
`Sizing.applyReport` on the matching handler. Omitting the profile keeps
the answer. An empty profile requests all three fallback defaults and clears the
answer. `PaletteProof.silent` checks the direct query and unchanged offer
trace on clearing or repeating an answer. `PaletteProof.resume` follows
an empty profile, an omitted profile and a known answer in order. With
mode 2031 on, only the last step attempts a report. In a scratch copy of
palette.rs, make the `let Some(scheme)` branch use the previous answer
when the new answer is absent. Re-extract and check that
`PaletteProof.updates` fails in the clearing case.
Successive steps carry the handler, revision and submission trace forward.
They use the same mode, colour, encoder, available permits and sender
observations. This does not show that two enqueues fit without a drain.
These are projections of the profile steps, not entire resize calls.
They don't establish object identity, count duplicate writes to the same
trace slot or cover intervening operations.

[QueryProof.encoded](QueryProof.lean) checks the Rust report wrapper from
scheme tag through the returned byte vector. Aeneas rejects `&raw mut written`
as an unsupported operation. [query.py](query.py) replaces that foreign
call with a reference adapter and omits the debug assertion. Supply the
actual encoder output for the tag, capacity, zeroed buffer and initial
count. Require valid pointers, matching ABI, a returned length at most
32 and a successful status in debug builds. The proof does not infer
Ghostty's bytes or status. [PaletteProof.pushed](ProfileTurn.lean) offers
exactly the returned prefix with no completion sender. Supply the observed
port and sender decision. Rejection records the warning argument, not
log delivery. No theorem here proves a PTY write.

Change the scheme tag or copy the whole buffer instead of the written
prefix. Re-extract and require `encoded` to fail. Drop a report's profile
or feed the handler its old background and require `viewport` or
`reportCall` to fail. Test the real reply paths separately with
`cargo test --locked -p server --test attach queries_are_answered_from_the_latest_profile_and_cell_size`.

### Profile color parsing

[Hex](../../../spec/V2/Hex.lean) separates the stated grammar (`false`)
from the Rust parser's tolerance for leading plus in a two-byte channel
(`true`). For example, `#+f+F+5` currently selects `#0f0f05`.
[RGBProof](RGBProof.lean) checks both grammars against `parse_rgb`
and supplies the extracted result to the profile application above.

[rgb.py](rgb.py) gives prefix removal and range indexing names for
extraction. The contracts handle a leading ASCII hash and in-bounds
slicing of ASCII input. The radix contract uses `Hex.byte true` for
two bytes in base 16. [verify-rgb](verify-rgb.rs) compares all 16,384
two-byte ASCII pairs against Rust's `u8::from_str_radix` and inserts each
pair at each position in the unmodified parser. This tests those library
assumptions; it doesn't prove Rust's standard library.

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

Challenge the log readers in a disposable checkout. After each mutation, check the real response and rerun [check.sh](check.sh) through `audit Record`, then restore the source. The Log block needs Model and StreamProof.

- In [follow](../../../crates/server/src/registry/runner.rs), change the conjunction of `closed` and `result.is_none()` to a disjunction. Poll a running command without a timeout. It now gives Internal instead of progress. Expect `Follow.checked` to fail.
- In [completed](../../../crates/server/src/log.rs), skip the check of `completion.incomplete`. With `abcd`, recorded offset 4, exit 7 and incomplete set, `record` from 1 with limit 2 can now return `cd` instead of Internal. Expect `Record.completed` to fail. If [read.py](read.py) also rejects a record change, first record that failure. To isolate Log, start a fresh run on the original inputs and pause before the first `mkdir Log`. Copy the changed `log.rs` (or `server-read.rs` for a read mutation) into the scratch directory, rerun [log.py](log.py) there and keep the new follow.rs. Restore the original log.rs or server-read.rs in scratch before continuing through `audit Record`. Otherwise [marker.py](marker.py) can reject the changed log.rs first.

Challenge the copies in a disposable checkout. Restore the original Rust between mutations and rerun on clean sources.

- Replace the derived `Clone` for `Exit` with one returning code 0 for every code. Confirm in Rust that copying 7 gives 0. Separately copy every signal as an empty string and check TERM. Re-extract each time: both `exitCopies` and `Follow.exitCopies` must fail. [check.sh](check.sh) stops on the first error. To test Log independently, run [check.sh](check.sh) through `compile Model FunsExternal Funs`. That includes Log types and the `audit()` definition. Jump to `compile Log FunsExternal Funs` and `audit Follow`. Skip the Model proofs so a failure there cannot mask the independent Log check.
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

For a retained table after that cleanup, [AfterExit](../../../spec/V2/RetainedReports.lean) admits any number of acknowledgements. Compare [exitRows and ackRecord](WaitAckRecord.lean) with the translated calls. Check both raw and resolved rows in order, including ticks and inherited apps. The rule excludes further program reports. It does not prove that every producer obeys the rule, or cover removal and reload.

On a kept PTY report `done` for `app` with an app name, `error` for `app/sub` without one and `working` for `tmp`. Exit, then acknowledge only `app/sub` twice. Compare `inspect` and zero-timeout status waits. The child inherits the app name and only its `seen` changes. The second acknowledgement returns no IDs. A status wait for `tmp` times out. In a disposable copy admit a fresh report after cleanup. Require `AfterExit.stable` to fail.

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
| `Pages.get`, `inspect`, `label` | [Dispatch](PagesDispatch.lean) distinguishes missing terminals and returns full records for inspect. Label checks bytes before lookup, then stopping. Success changes only the label in the edit callback and offers a change before replying with the original record-free capture. Selection can substitute a newer row in the event. |
| `Pages.loopPage`, `pageOf`, `list`, `subscribe` | [Page selection](Pages.lean) starts strictly after the supplied key. It takes the longest prefix within the count and byte rules. With no replay parameters, [subscription](PagesDispatch.lean) uses this same first page and the journal cut, even on a repeat. |
| `V2.Pages.membership`, `ascending`, `resume`, `advance` | For ordered, distinct keys matching terminal IDs and positive count, a continuation names the last emitted ID. If terminal IDs stay fixed across requests, the next candidates are exactly the remaining IDs and strictly fewer, even if session fields change. |
| `V2.Pages.firstException`, `envelope`, `defaultItem`, `Pages.defaultList` | [Sizing](../../../spec/V2/PagesBudget.lean) charges compact session bytes plus one, reserving 4 KiB for the reply. The first item bypasses the byte budget, not the count. An oversized single item may still lead to an error. |
| `Pages.defaultList`, `defaultSubscribe` | Given the item and envelope bounds, the compact [list and fresh subscription replies](../../../spec/V2/BudgetJoin.lean) selected by dispatch fit the default frame. Compare [page members](../../../spec/V2/PageJson.lean) with and without a cursor. |

Inspect [the adapter](pages.py) against [membership](../../../crates/server/src/registry/runner.rs), [registry](../../../crates/server/src/registry.rs), [session](../../../crates/server/src/session.rs) and [control](../../../crates/server/src/control.rs). Review the omitted context before refreshing the digest. The adapter owns range keys and expands method pointers into closures to avoid unsupported lifetime relations. The handle-only projection erases [slot writes](#session-summary-order). It moves the shared-handle clone into terminal selection and gathers handles before the loop. The [index model](Model/FunsExternal.lean) supplies ordered map lookup and range and runs the extracted filter callback. This assumes key order agrees with Rust, stable membership, pure selection, identity-preserving handle clones and successful locks and allocation. Gathering handles does not read sessions.

The adapter requires the exact `pwd_path(&live.term.pwd())` call and supplies the normalized result. The other inputs supply screen values, current command, resolved records and selected attention. Check their producers separately. The shared Aeneas string conversion uses a 32-bit byte bound on title and path before truncation. Live ring lengths must fit usize and stream offsets u64. The edit callback returns its session by value. The trace observes its result, the explicit emit and reply calls, not dirty tracking, pending events, parking, publication or delivery. For the stopping branch, compare the extracted `internal` in pages.rs with registry.rs. The adapter specializes the display argument to `&str` and uses `into()` for the diagnostic. [The shared error projection](PagesView.lean) maps the returned code to [`LabelError.code`](../../../spec/V2/Pages.lean). The proof ignores diagnostic text.

[The projection](PagesView.lean) checks named fields directly against the generated message, including nested records. Swap only kind and app in `Pages.record`. The observation and the reply both use that helper, so `Pages.session` alone can still pass. Require both `Pages.projection` and [the inspection example](PagesExample.lean) to fail. The latter also catches an encoder that writes the record kind to the app field.

Compare the [Session object](../../../spec/V2/SessionJson.lean) with the [wire fields](../../../crates/proto/src/message.rs). `Pages.Example.parkedReply` takes the page selected by LIST and checks the ordered reply object. Keep the next ID, omit absent optionals and truncate the title `aé` to `a` under a two-byte limit. This checks the model on that observation, not Serde.

Page proofs require a successful codec with the stated encoded lengths, and the sum of all candidate charges to fit usize. The compact reply model includes escaped next ID, optional subscription counters and request ID. `Envelope` requires IDs of at most 36 bytes and decimal fields of at most 20 bytes. The default bound assumes the advertised text and argument byte limits, no more arguments than the control byte limit, and at most 384 KiB of other encoded material, including attachments and attention. These are sufficient conditions, not a proof that every writer, restored file or serde implementation meets them. Check [large pages](../../../crates/server/tests/limits.rs) separately.

Challenge [the examples](PagesExample.lean) in a disposable checkout. `Pages.Example.defaultReplies` runs list and a fresh subscription on the same parked session at the default page and frame limits. It supplies the compact model bytes (201 for this item), not Serde. Drop a byte from the supplied codec or make the first page empty; each change should break the example. The other examples use a one-byte codec to isolate paging. Cut at one item, skip the pipe and resume at the interactive command. With two bytes of label room, accept `é`; reject `éx` even for a missing terminal. Change `bytes > budget` to `>=`, skip the first over-budget item, expose records in list or suppress them in inspect. Change `Internal` to `LimitExceeded` in the `internal` helper in registry.rs. Check that the new code reaches the translated helper and breaks `Pages.label`. Re-extract each changed branch, reviewing any digest mismatch first. Require the affected proof to fail, then restore it and rerun. On real Rust use `list_pages_by_id` and `a_label_change_is_announced_and_limited` in [control tests](../../../crates/server/tests/control.rs).

### Exit before retirement

Run the [wait → remove test](../../../crates/server/tests/events.rs) with
`cargo test -p server --test events wait_then_remove_numbers_exit_first_live_and_in_replay`.
Do not wait for the exit event first. Check the result and final cursor
in both streams. A change can already show exit before the final marker.
This test alone cannot force the race.

- [ExitOrder](../../../spec/V2/ExitOrder.lean) distinguishes launched and startup terminals. Check the number sequence, the unique exit before the first successful take, the separate removal offer, and absence after folding the removal and subsequent events. It does not update old page rows that a client never reconciles.
- [ExitProducers](ExitProducers.py) inventories lexical sites in the daemon and CLI, including event vectors, gate writes and retirement. Inspect `create`, `register` and `run`: each new screen gets one completion task after registration. Plain commands retire without a screen. Verify the same session, exit operand, ID and no second completion. The ID allocator must not reuse an issued or loaded key. [ExitBatch.created and ExitBatch.managed](ExitSchedule.lean) join registration with the [translated completion paths](OutputLog.lean), including unsuccessful log publication. Each completed terminal task calls the end handler exactly once for that screen and result. A plain command has no terminal dispatch. Recheck the guarded spawn sites, capture bindings and single invocation on normal completion. Supply the observed PTY polls and log outcomes. Site counts do not resolve aliases, macros or scheduler behavior.
- [ExitBatch.source](ExitSchedule.lean) connects [the end snapshot](ExitSnapshot.lean) to [the publisher](PublicationSources.lean). Match the lifecycle drain handle to the observed vector, the PTY result and the held post-seal session fields. A drain can include changes, never another lifecycle transition for that ID. Check `emit_all` and `finish` in journal.rs. These record candidates before [summary selection](#session-summary-order), not necessarily the final rows. Each offer has its own registry critical section. [The projection](publication.py) records calls and guard boundaries; inspect the state guards of `emit` and `retire` before updating their digests.
- [ExitSchedule](ExitSchedule.lean) allows ordinary offers between drain elements, publication and retirement. Match the locked status, installed handle, lookup, timer and per-offer map observations to one terminal. Assume fresh mutex identity, faithful Arc clones, successful locks, program order and mutex exclusion. A wait on the held gate cannot return. [AttachmentEnd](AttachmentEnd.lean) checks transmission through direct and deferred requests. [ExitDelivery](ExitDelivery.lean) checks two contenders, both startup statuses, the successful take and journal segments for **raw** candidates. Use [ExitChoice.delivery](ExitChoice.lean) for the selected journal. Only without overtaking does the exit have to carry the entire sealed row. Instantiate the schedule with the sealed snapshot from `ExitBatch.source`. The single end handoff matches the installation count and the exit result for that ID. The same snapshot must finish the raw drain. [A segment](ExitJournal.lean) requires prior receipts whose numbered events match the preceding offers and whose encoded frames equal the journal history from the start cut, not just its length. Supply the current subscribers and encoder under the existing bounds. [The raw publisher](PublicationTrace.lean) still accepts a late exit if a caller violates the schedule.
- In disposable copies, refresh the relevant source digests and challenge duplicate ends, extra producers, replacing clone by take, a missing gate on either branch or timer, and swapping release and exit. Distinguish refusal to extract from a changed Lean result. An early release must break `critical`; substituting a pre-seal cursor must break the snapshot proof or witness. Confirm that stale changes are suppressed but late attachment closes remain possible.

The schedule covers protocol callers in the shipped server. It is not a proof of arbitrary library users injecting events, of OS delivery, or of a globally consistent session page.

### Event publication

Check [the event contract](../../../PROTOCOL.md#events) against [typed offers](../../../spec/V2/Publication.lean), [the registry](../../../crates/server/src/registry.rs), [session effects](../../../crates/server/src/session.rs) and [attachment teardown](../../../crates/server/src/attach.rs). A pending event is not yet numbered. A subscriber's first page may already show a change that gets its number later.

| Claim | Result |
| --- | --- |
| [Retirement](PublicationRetirement.lean): `retirement`, `lateChange`, [`suppress`](Publication.lean) | Retiring a standalone or managed terminal blocks even a stale viewport change. An unsaved completion can leave a command entry but not a terminal. No number, writer attempt or retention change while absent. |
| `variant`, `discriminator`, `coverage`, `envelope` | All 13 Rust constructors map to their own [event kind](../../../spec/V2/EventKind.lean). Check the constructor order against the shared list. Every kind has a Rust witness and the expected protocol spelling. This checks the typed projection, not serde or the fields and reasons of status changes. |
| `commit`, `fanOut` | This journal gate checks only changes. Check [prior slot selection](#session-summary-order) separately. An accepted event gets the next number on channel zero. Every subscriber gets one send attempt with the same bytes used for retention. Only successful writers remain, in order. Use the journal bounds above. |
| `subscribeLive`, `firstLive`, `refusedReplay` | Reply and attempted replay precede registration and the next fan-out. Check an empty subscription with a rejected first live write, and a replay refused after its first accepted frame. |
| [Sources](PublicationSources.lean) | Check pending-event order, visible and hidden launches, exit and removal decisions, server attachment handles and closure reasons. Announcement compares title, pwd, attention and current command. It doesn't announce input time alone. |
| [Effects](PublicationEffects.lean) | Check ordered callbacks and an arbitrary list of pending notices. Each command mark precedes its event with the same offset. Check bell intervals against the last emitted bell, truncate both notification fields and request one final announcement if changed. |
| [Pieces](PublicationPieces.lean) and [carry](PublicationOffsets.lean) | Enumerate BEL and ESC-backslash cuts and a single final end. Each valid write passes the requested slice at base plus end. A trailing ESC holds the suffix starting with the first notice at the final offset. Only an initial backslash advances those offsets on the next write. |

Inspect [publication.py](publication.py) and the extracted journal.rs. The adapter splits mutex-protected mutation into lookup, stamp, writer retention and journal update. Aeneas can't translate the complete locked method and serializer. It rewrites terminal lookup's `and_then` as an explicit branch. For IDs whose UTF-8 lengths fit u32, feed the state returned by [Life.withdraw](Life.lean) to the publication gate. The map, handle, error strings, clock and recording writers are [models](Publications/FunsExternal.lean). For any encoder, `commit` joins the stamp and journal at the same pre-update sequence. It doesn't verify JSON, lock ownership, unique IDs, races, delivery or a global snapshot.

[PublicationVocabulary](PublicationVocabulary.lean) checks the finite sender choices. Compare the third line of catalog.jsonl with [Discovery](../../../spec/V2/Discovery.lean). It contains Rust spellings for status reasons, progress states, CLOSED reasons, program states and the ACKABLE slice. [ReportProof.allowed](ReportProof.lean) checks each translated `can_ack` result. The [producer laws](../../../spec/V2/StatusEvents.lean) apply to the corresponding report, ACK, cleanup and load batches. [Observed.validEvents](Observed.lean) carries those constraints to typed events. The shared reason enum alone accepts combinations the server never sends.

In a disposable copy swap the Serde names for clear and evicted. The enum round trip can still pass, but the finite comparison must fail. Separately, change a removal to use `ack` in the report rule, or widen the event progress limit to 101. Expect `reportReasons` or `progressLimit` to fail.

Supply each bell timestamp in nanoseconds from one relative epoch. Both [event](publication.py) and [transfer](SnapshotTransfer.py) adapters use std instants for observed Tokio instants. For bells the pinned Tokio implementation subtracts the wrapped std instants with saturation at zero. Compare representable elapsed durations, not absolute clock values.

For event sources supply the caller's snapshots and decisions to invoke each operation. Pending writers record calls, not concurrent publication. `ended` proves the pending suffix precedes the exit. A subsequent removal call adds the same ID. Exit validity requires an exited snapshot with an exit value. The remove-on-exit flag alone doesn’t guarantee a later call: check shutdown, the grace period and retirement separately. Check the loop over pieces and the timing of Ghostty callbacks separately: the adapter observes one terminal write, not its implementation. It doesn't prove that the engine ignores OSC 99, sends progress removal on reset or supplies percentages in range. Mark and report calls are observations, not proofs of command and status changes inside those calls. Allow vector room, in-bounds slices, u64 offset sums and u32 UTF-8 lengths for notifications. Review iterator dispatch in the extracted model: the range uses checked steps. Neither missing overflow step method may be called.

In a disposable copy, project `SessionCreated` to `sessionChanged` and check that `variant` fails. Swap the distinct names for `session_created` and `session_changed`; `discriminator` must fail. In journal.rs after the digest check, disable the terminal guard, invert the send predicate, change the 100 ms threshold or omit the held offset increment. Re-extract each change separately. Expect failures in `suppress`, `visitAll`, `coalesce` or `drainMap`, respectively. In an isolated Rust copy run `cargo test --locked -p server --test events`: disable the stale-change guard, set the threshold to zero or omit the offset shift. Expect the late-change, bell or split-ST test to fail. Restore and rerun.

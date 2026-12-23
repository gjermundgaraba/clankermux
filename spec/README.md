# Protocol v2 rules

Find the promise in [PROTOCOL.md](../PROTOCOL.md), then follow the index
to its model, implementation and independent checks. Lean is authoritative
only for the rules it states. Change those rules in Lean first. The coverage
tables list what is missing. The Rust catalog and protocol prose define the
remaining rules.

| Contract | Where to look |
| --- | --- |
| [Wire and limits](coverage/wire.md) | Frame tags, headers, binary payloads, decoder and default limits |
| [JSON and discovery](coverage/json.md) | Conventions, payloads, method signatures, schemas and generated types |
| [Connection](coverage/connection.md) | Carriers, handshake, access, request lifetimes and errors |
| [Sessions](coverage/sessions.md) | Creation, commands, logs, process exit, removal, persistence and shutdown |
| [Events](coverage/events.md) | Session views, subscription, status and acknowledgement |
| [Attachments](coverage/attachments.md) | History, opening, snapshot cuts, stream finality, gaps and closing |
| [Clients and input](coverage/client.md) | Bootstrap, terminal effects, PTY writes, size and queries |
| [Reads and waits](coverage/reads.md) | Screen, command marks, text pages, search and deadlines |

**Open** marks a missing law or Rust proof. **Counterexample** marks
observed behavior that conflicts with the written contract. Neither is
evidence of conformance.

The [Rust verification skill](../.agents/skills/verify-clankermux-rust/SKILL.md)
also checks implementation lemmas against local models. A lemma, a schema
comparison or a [live test](../.agents/skills/verify-clankermux/features/README.md)
alone does not establish conformance. Test links name ways to check a path,
not a receipt for a particular revision.

When changing a promise, update the relevant row. Split it if only part
has a proof. Link the Lean law, the actual Rust operation and caller,
the audited theorem and its assumptions. Identify missing steps between
them. Review changes to the prose and any removals against the previous
contract: a renderer can check region names, not the meaning of a paragraph.

## Link a law or proof

Keep each table in one block with its header and outer pipes. Use one
line per row and no blank lines. In the two middle columns, link full
declaration names separated by commas, for example
[V2.run_append, V2.exitIsFinal](V2/Finality.lean).
Link each Rust theorem to the file defining it, not the one importing it
for the audit. If a law has no Rust proof, start the Rust cell with
`Open:`. Keep tests and supporting lemmas in the observations column.

[The index check](Coverage.lean) runs in `spec/check.sh`. It checks the
tables, local links, protocol headings and JSON exports, and looks up
the named laws in the compiled v2 modules. Register every Lean file under
`V2/` in [build order](check.sh). Don't declare axioms there.

In the [full Rust check](../.agents/skills/verify-clankermux-rust/check.sh),
audit every public theorem you write in these modules exactly once, even
without a coverage link or a Rust proof. This includes helpers outside
the `V2` namespace. The checker skips private lemmas, projections and
proofs with no separate source range for their name, such as derived
instances.
Reserve `V2.` for spec laws in the audits. The checker also resolves the
linked Rust theorems and requires their audits. Reviewers still check
what each theorem proves and any removal of a law.

## Where to change an exported fact

Edit the definitions, not the JSON or generated tables. [Export.lean](Export.lean)
writes rule inputs for the [renderer](../crates/proto/src/render.rs) and
comparisons for frames and access. The [Rust catalog](../crates/proto/src/catalog.rs)
supplies generated tables outside `rule` regions and the
[TypeScript types](../crates/proto/src/typescript.rs).

- [Header](V2/header.json): [Wire.lean](V2/Wire.lean) defines the fields,
  order, widths, little-endian bytes and flag behavior. [Limits.lean](V2/Limits.lean)
  defines the protocol version and header length. The renderer sums the
  widths to place the fields and checks the total against Rust. The
  exporter takes the outgoing flag byte from the model and supplies
  the explanations.
- [Default limits](V2/default-limits.json): change the values and units in
  [Limits.lean](V2/Limits.lean). The renderer compares serialized Rust
  defaults by name and value. [Rust field descriptions](../crates/proto/src/limits.rs)
  say what is counted. The [table tests](../xtask/src/wire.rs) check the
  printed header layout and limit quantities, not the descriptions.
  See [wire coverage](coverage/wire.md) for CLI overrides, WELCOME,
  enforcement and restored values.
- [Carriers](V2/carriers.json): [Listener.lean](V2/Listener.lean) supplies
  transport names as variants, Unix path components, requested modes and
  ports for flags without values. [Export.lean](Export.lean) supplies the
  displayed names and rule text. The [source guard](../.agents/skills/verify-clankermux-rust/settings.py)
  detects changes to the Rust option declarations. It does not compare
  the ports with Lean. The [bind proofs](coverage/connection.md) start
  after option parsing.
- [Stream finality](V2/finality.json): edit `step` and the trace adapter in
  [Finality.lean](V2/Finality.lean), not the [table](../PROTOCOL.md#stream-finality).
  The exporter enumerates the transitions and supplies the examples
  and scope text.
- [Browser cases](V2/browser.json): [BrowserExport.lean](BrowserExport.lean)
  supplies a snapshot line, OUTPUT payloads, expected text, VIEWPORT fields,
  INPUT bytes and the next OPEN cursor. The [worker tests](../web/packages/clankermux/test/client/worker.test.ts)
  use WASM to encode the input snapshot. Lean appends the bytes that
  [accept](V2/Receive.lean) says to write, in order, to the chosen snapshot
  line. Each line is printable ASCII that fits without wrapping. No engine
  output supplies the expected text. See [client coverage](coverage/client.md).
- [Size](V2/size.json): [Size.lean](V2/Size.lean) lists the policies.
  [SessionJson.lean](V2/SessionJson.lean) names them on the wire.
  [Export.lean](Export.lean) supplies the descriptions.
- [Queries](V2/queries.json): [Queries.lean](V2/Queries.lean) selects the
  answer source for each family. [Palette.lean](V2/Palette.lean) defines when
  to attempt a scheme report. The exporter supplies the query names and
  descriptions and formats the fallback colours from [Colors.lean](V2/Colors.lean).
  See [client coverage](coverage/client.md) for the Rust handlers and what
  remains open in Ghostty.
- [Frames](V2/frames.json): [Wire.lean](V2/Wire.lean) defines the names,
  tags, directions, channels and payload classes. The [catalog check](../xtask/src/wire.rs)
  compares all rows in order. It does not check a parser.
- [Access](V2/access.json): [Access.lean](V2/Access.lean) defines method
  names, classes and minimum proxy access. [Errors.lean](V2/Errors.lean)
  defines error codes and which keep an attachment. The [comparison](../xtask/src/access.rs)
  checks method metadata, error names and the attachment keep set.
  The [admission proof](../.agents/skills/verify-clankermux-rust/Access.lean)
  checks the server's scoped filter against `scopedMethod`, the source
  of the exported `scoped` list.
- [Payload cases](V2/payload.json): [PayloadExport.lean](PayloadExport.lean)
  evaluates selected [payload rules](V2/Payload.lean). The [Rust checks](../xtask/src/payload.rs)
  run the supplied cases, not all values of every type.
- [Discovery](V2/discovery.json): [Discovery.lean](V2/Discovery.lean) and its
  imports define payload shapes, method signatures and advertised errors.
  [DiscoveryExport.lean](DiscoveryExport.lean) projects schemas, defaults
  and local references. The [comparison](../xtask/src/discovery.rs) checks
  definitions, frame and event schemas, method rows and per-method subsets.
  It ignores description text and does not check example semantics or
  prove that a decoder binds each value to the right field.
  The [server test](../crates/server/tests/dispatch.rs) checks one exported
  invocation per method on an empty server without a log directory.

The [wire proofs](coverage/wire.md) use the definitions, not the JSON.
[Decoder.lean](V2/Decoder.lean) models pushes and polls through the first
header error. A missing frame differs from an empty one. A complete frame
leaves the next frame's bytes for the next poll. [Output.lean](V2/Output.lean)
puts the little-endian u64 offset before the PTY bytes. The prefix
length and tail byte limit live in [Limits.lean](V2/Limits.lean), not
in the header table.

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
byte for byte. Normal builds and CI use committed JSON, not Lean.
`cargo xtask protocol --check` checks the committed payload cases,
catalog metadata and rendered method rows. It requires every
[declared region](../xtask/src/main.rs) exactly once and compares the
rendered Markdown and TypeScript with the committed files.
`just check` also runs the printed header and limit tests and the server
probes through `cargo test --workspace`. Neither command runs the
[Rust proofs or their source guards](../.agents/skills/verify-clankermux-rust/SKILL.md).
Editing an export and its consumers together can pass both commands.
Only `spec/check.sh` compares the exports with Lean.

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

[FirstBad.lean](V2/FirstBad.lean) proves the index for arbitrary batch
boundaries. Every slot accepts the prefix before that event, but at least
one rejects the prefix including it. For a single supplied server epoch and
32-bit channels this agrees with [the instance scan](V2/Instances.lean),
regardless of how successful opens are numbered.

- `examples` start with a successful open and a completed snapshot at
  cursor (0, 0). Mode `bootstrap` stops at `SNAPSHOT_READY` instead;
  `snapshot` carries the remaining bytes. [History](V2/Stream.lean) supplies
  each example's offsets and marker numbers per connection and channel.
  The first bad frame can precede the client applying held frames.
- `projection` isolates instance and frame selection, including deliberately
  invalid conversations. These are not instructions for client recovery.
- `reconnect` compares a fresh snapshot of an ended session with resuming
  the same session from (0, 0). The session produced `hello` and exited with
  code 7 while disconnected. The snapshot reflects both at (5, 1); a genuine
  resume replays them. Finality alone doesn't distinguish those obligations.

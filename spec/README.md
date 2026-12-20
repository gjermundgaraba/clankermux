# Protocol v2 rules

Start with the promise in [PROTOCOL.md](../PROTOCOL.md). The index below
points to its model, implementation and independent checks. The Rust catalog
and protocol prose still define the parts not yet specified in Lean.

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

## Binary frames

[Wire.lean](V2/Wire.lean) defines the tags, frame classes, header and
complete-message parser. Changing a tag changes both the lookup rule and
the [frame export](V2/frames.json). The [Rust proof](coverage/wire.md)
checks the implementation against the Lean rules, not the export.

[Decoder.lean](V2/Decoder.lean) models pushes and polls through the first
header error. The observation list distinguishes a missing frame from an
empty frame. A complete frame leaves the next frame's bytes for the next
poll. [Output.lean](V2/Output.lean) gives the eight-byte little-endian
offset and unmodified body of an OUTPUT payload, not the frame header.

## Defaults and header layout

[Limits.lean](V2/Limits.lean) defines the default limits, protocol version,
header size, output prefix and tail byte limit. [Wire.lean](V2/Wire.lean)
gives the header fields in order. The renderer computes their offsets from
the exported widths and checks the total against Rust. It also compares
the exported limits with the serialized Rust defaults. The Meaning column
uses the same field descriptions as the Rust catalog.

## Stream finality

[Finality.lean](V2/Finality.lean) defines [stream finality](../PROTOCOL.md#stream-finality).
Edit `step` there, not the table.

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
`cargo xtask protocol --check` requires every [declared region](../xtask/src/main.rs)
exactly once and checks the [header](V2/header.json),
[defaults](V2/default-limits.json) and [finality](V2/finality.json) regions
against their exports.
It also compares all 19 [frame rows](V2/frames.json) with the Rust catalog
by name, byte, sender, channel and payload class, in order. Editing both
sides together can pass that check. Only `spec/check.sh` checks the exports
against Lean.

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
  `snapshot` carries the remaining bytes. Use contiguous offsets and marker
  numbers. The first bad frame can precede the client applying held frames.
- `projection` isolates instance and frame selection, including deliberately
  invalid conversations. These are not instructions for client recovery.
- `reconnect` compares a fresh snapshot of an ended session with resuming
  the same session from (0, 0). The session produced `hello` and exited with
  code 7 while disconnected. The snapshot reflects both at (5, 1); a genuine
  resume replays them. Finality alone doesn't distinguish those obligations.

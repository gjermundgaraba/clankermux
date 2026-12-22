# Agent conventions

You are the owner and long-term maintainer of this codebase, and its design is up to you.

Code carries no comments except legal headers, foreign/platform gotchas we cannot change, public-API docs, issue/RFC links, and lint-required directives; express intent through names and types.

Run `mise install` for the pinned tools, `just browsers` for the web dependencies and Playwright Chromium, then `just check`. For changes under [spec/](spec/README.md), also run `spec/check.sh` before merging. It checks the Lean rules and regenerates the export for comparison; `just check` only sees the committed export.

## Working on a change

Follow the [design principles](.agents/principles.md) and use the [project skills](.agents/skills/) for the task at hand.

- Run [verify-clankermux-rust](.agents/skills/verify-clankermux-rust/SKILL.md#parameter-visitors-and-writer-calls) for changes to proto derives, locked Serde dependencies, release features or the JSON codec projections.
- Start a ticket with `ticket-spec`. Use `issue-tracking` for tracker work and `spec-review` and `long-term-review` for independent reviews.
- Use `architecture` for design, `deslop` for unnecessary complexity, `no-comments` for the comment rule above, `blast-radius` for downstream risks and `correct` for recurring mistakes.
- Follow the [reviewer guide](.agents/reviewers.md) when reviewing and `review-findings` when acting on findings. Use `technical-writing` and `unslop` for prose.
- Use `landing-a-change` to prepare a PR and the [handoff guide](.agents/handoff.md) to report the result. Run `just check` before every commit. Use `verify-clankermux` for live proof and `maintain-verification-skill` when its map needs updating.
- Use [create-formal-verification-skill](.agents/skills/create-formal-verification-skill/SKILL.md) to plan or add Aeneas proofs for Rust guarantees and [maintain-formal-verification-skill](.agents/skills/maintain-formal-verification-skill/SKILL.md) to audit existing proofs and bounded checks after source changes.
- Use [verify-stream-retention](.agents/skills/verify-stream-retention/SKILL.md) for changes to output retention, marker eviction or resume cursors. Run [verify-clankermux-rust](.agents/skills/verify-clankermux-rust/SKILL.md) for changes to CLI carrier binding and stdio relay selection/completion (including `SOCKET_ENV`), byte retention, reads, offsets, marker numbering, eviction, the marker retention decision, `latest_seq`, `seq_at`, `markers_after`, `proto::cap`, the frame loop in `Task::pull`, cloning of `Exit` or `Exited`, frame tags, direction, channel rules, payload classification, header encoding, JSON frame encoders, frame parsing, `FrameDecoder`, the binary output layout, `dispatch`, `ack`, `send`, `payload` or `resize` in `crates/server/src/control.rs`, `Event` (including variant order), `ProgramState` (including `ACKABLE` and `can_ack`), `StatusRecord`, `StatusReason`, `Session`, `Attention`, `AckParams`, `Acked`, `SendParams`, `SendWait`, `CreateParams` (including `Default`), `RunParams`, `Started`, `OnExit` or `SizePolicy` in `crates/proto/src/message.rs`, or any part of `crates/server/src/lib.rs`, `crates/server/src/pty.rs`, `crates/server/src/ws.rs`, `crates/server/src/connection.rs`, `crates/server/src/attach.rs`, `crates/server/src/cache.rs`, `crates/server/src/log.rs`, `crates/server/src/registry/runner.rs`, `crates/server/src/commands.rs`, `crates/server/src/session.rs`, `crates/server/src/records.rs`, `crates/ghostty-vt/src/keys.rs`, `crates/ghostty-vt-sys/src/bindings.rs`, `crates/ghostty-vt/src/error.rs`, `crates/ghostty-vt/src/formatter.rs`, `crates/ghostty-vt/src/terminal.rs`, `crates/client/src/attachment.rs`, `crates/client/src/connection.rs`, `crates/client/src/queue.rs`, `crates/client/src/expect.rs`, `crates/client/src/vt.rs`, `crates/clankermux/src/attach.rs`, `crates/clankermux/src/attach/activity.rs`, `crates/ghostty-vt/src/snapshot.rs`, `crates/server/src/wait.rs`, `crates/server/src/park.rs`, `crates/ghostty-vt/src/lib.rs`, `crates/ghostty-vt-sys/build.rs`, `crates/ghostty-vt-sys/src/lib.rs`, `vendor/libghostty-vt/LIB_VERSION`, `crates/server/src/registry.rs`, `crates/server/src/read.rs` or `crates/server/src/vt.rs`, including tests.

## When to benchmark

Add the `benchmark` label when a PR claims a speedup, needs evidence for a performance tradeoff or could regress a hot path. Examples include PTY streaming, backpressure, reads and search, snapshots, session memory, frame packing, painting and keyboard input. Label changes to the benchmark suite itself to verify the report. Skip routine docs, formatting and refactors outside those paths.

Use `gh pr edit <number> --add-label benchmark` once the PR is ready to measure. Each push while labeled runs the full suite. Check the bot comment against the latest head before citing it. Investigate warnings and gaps with a rerun or paired local measurements on the same host. Include regressions when reporting a speedup. Leave the label on through merge to contribute the result to the [baseline](README.md#measurements).

## Test rule

Keep tests that catch a caller-visible regression or protect a hard boundary that types, lint and other tests miss. Favor the outermost interface that still identifies what broke. Before removing a test as redundant, identify the surviving assertion that catches the same regression.

## Rules the design relies on

Preserve the server's ownership of PTY writes and the [access rules for each carrier](PROTOCOL.md#carriers). Respect [frame and resource limits](PROTOCOL.md#limits), [snapshot consistency](PROTOCOL.md#snapshot) and [atomic saves and exclusive state ownership](PROTOCOL.md#persisted-state). Keep native and browser clients aligned with the [protocol](PROTOCOL.md) and the pinned terminal engine. Check memory safety and resource lifetimes at foreign interfaces.

## Questions for the user

Use `asking-the-user` for unresolved product choices, risks to saved data or active work, and decisions outside the request. Respect prior decisions, the intended PR base and draft status. Publishing a release or deploying a consumer needs its own authorization.

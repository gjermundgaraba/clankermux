# Status and events

A program reports completion or trouble. A user can find the record that needs attention, acknowledge it and observe events missed while disconnected.

## Sub-features

- `status-attention` prioritizes blocked work, unseen errors, unseen completions and ongoing work, in that order.
- `status-ack` marks a named record or all eligible records seen.
- `events-replay` resumes a numbered stream for the same server lifetime.

## How to get to it (user POV)

Use `wait --status`, `list`, `inspect`, `ack` and `events`. A control client can subscribe using its cursor. An opted-in web terminal can acknowledge on focus.

## Driving it with verify.mjs

**Preconditions**

Run `"$verify" status`. The first session emits OSC 7501 with `state=done:id=build` and stays running.

- **Find the report.** `wait --status done` must return `build`. Confirm `inspect` names that exact record under attention.
- **Replay.** `events --after 0` must deliver sequence 1 as `session_created` with the same ID. Preserve the incarnation from stderr and the event JSON from stdout.
- **Acknowledge.** `ack` with record `build` must return just that ID. Check that the record is seen and attention has cleared using a fresh `inspect`.
- **Check automatic acknowledgements.** Run `pnpm -C web/packages/clankermux exec vitest run test/client/worker.test.ts -t 'ack on focus'`. Neither an empty nor a nonempty success should trigger another request on its own. A new report for the same record during the request should prompt one more check, not parallel requests. On reconnect, check that a retained screen alone can't trigger an acknowledgement. An eligible resume or decoded screen can; a refused or blocked reopen cannot. A later session summary or removal before the screen decodes supersedes the description in `ATTACHED` for this check.
- **Check the other entry points.** Run `cargo test -p server --test events` and `cargo test -p clankermux --test cli` for repeated records, multiple acknowledgements, retention, gaps and stale incarnations. Run `pnpm -C web/packages/clankermux exec vitest run test/control/live.test.ts` for subscription replay and `pnpm -C web/apps/client exec vitest run test/browser.test.ts -t 'done record'` for opt-in versus opt-out focus.

## Gotchas

A completed job record can belong to a running shell. An opted-in web terminal must be focused and connected to acknowledge the current `done` or `error` attention. A blocked record takes priority and can leave a completion unseen.

A new daemon has a new event incarnation. Never compare a bare sequence across restarts.

# Restart and recovery

A user returns after a stopped daemon and finds saved terminal content under the original ID. A restored screen has no live process.

## Sub-features

- `restore-park` saves terminal state and session metadata on shutdown.
- `restore-read` reopens the saved screen and history after restart.
- `restore-failure` covers abrupt shutdown, damaged generations and a second daemon trying to use the same state.

## How to get to it (user POV)

Run `serve` with a private state directory and connect with `list`, `inspect` and `read`. Reconnect using the same socket and state after shutdown. A browser viewer can also reconnect across a restart.

## Driving it with verify.mjs

**Preconditions**

Run `"$verify" restore`. Only this run's daemon and synthetic `saved` session are eligible for shutdown.

- **Write.** The runner sends `restore-42` to `/bin/cat` and waits for a match followed by quiet. Save the running session's history.
- **Stop.** Check that shutdown finishes and a nonempty `snapshot.ghostsnp` and companion `session.json` exist under the session ID in the private state tree. Capture the generation path before restarting.
- **Reopen.** The new daemon must list exactly that ID. Read twice, compare the text with the live history, require `restored` and verify there is no PID. Sending input must fail with exit code 1. Remove the session and confirm its absence.
- **Check other paths.** Run `cargo test -p server --test park --test read` for saved screen, history, bad files and version checks. Rename a restored session while the metadata file cannot be written. Restore write access and restart. Verify that both the new label and original screen survive. Run `cargo test -p clankermux --test cli a_killed_server_restores_what_was_parked_after_a_change` for abrupt loss. Run `pnpm -C web/apps/client exec vitest run test/browser.test.ts -t 'server restart'` for browser recovery and gap reporting.

## Gotchas

The Unix socket pathname can remain after shutdown. Wait for the new listener and a successful API reply. A program that already exited and was kept can return as `exited`. For abrupt loss, wait for a completed park before expecting the new data. Never stop a developer's server or reuse a user's persisted sessions.

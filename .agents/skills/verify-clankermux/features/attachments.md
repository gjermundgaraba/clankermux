# Native and shared attachments

A user attaches without taking the terminal away from another viewer, detaches while leaving the process alive, and returns to the right screen even after a gap.

## Sub-features

- `attach-native` enters and leaves an interactive PTY, forwards keys and restores terminal modes.
- `attach-size` applies latest, smallest or fixed size across attached clients.
- `attach-detach` distinguishes a local detach from removing a named remote channel.
- `attach-resume` resumes retained output or starts a fresh snapshot.

## How to get to it (user POV)

Use `attach` on a session or `create --attach` for a new program. Use `attach --read-only` to watch. The default detach prefix is Ctrl+backslash followed by `d`. Use `inspect` for channel IDs, `detach` for another viewer, and `resize --policy` for sizing. The [web demo](browser.md) and browser client share these sessions.

## Driving it with the PTY harness and verify.mjs

**Preconditions**

A usable PTY is required. Run `"$verify" attach` to drive the native release CLI from an outer Clankermux PTY. The tests allocate their own terminals and use a private server. Run `"$verify" sessions` and `"$verify" browser` for fixed geometry and two real viewers. Include the following for native or shared attachment changes.

- **Create and attach.** The driver launches the CLI with `create --attach --keep --detach-key C-a` and `/bin/cat`. Wait for the nested session to report one writable attachment. Type `native-42` and Enter into the driver. Require both echoed lines in the nested screen and the text in the outer terminal.
- **Watch and detach remotely.** Keep the driver attached. Launch `attach --read-only` in another PTY. Check for `native-42` from the snapshot, type `viewer-42` through the driver and wait for live viewer output. Use the viewer's inspected channel for `detach`. Require the viewer to exit and only the original writer's channel to remain. Type `survivor-42` through that writer and check both echoes.
- **Detach locally.** Send Ctrl+A then `d` to the driver. Its process must exit with code zero. Check that the nested terminal remains running with no attachments.
- **Check independent PTY behavior.** Run `cargo test -p clankermux --test cli` for terminal reset, literal detach prefix, clipped repaint, reconnect, signals and exits.
- **Share and resize.** Run `cargo test -p server --test attachments`. Check both viewers, all three policies, the channel that owns size and the effect of closing one channel.
- **Resume.** Run `cargo test -p server --test attach` for retained output, an expired cursor, a slow viewer and a fresh snapshot. A rejected future marker must leave the original size, marker and attachment list unchanged even if `OPEN` requests a resize. Run `cargo test -p client --test live --test loss` to check that native clients converge after link cuts and load a fresh snapshot when the ring no longer covers the gap. Compare with the lost-connection browser test in the [demo recipe](browser.md).
- **Fall behind during output.** In the server's `gap_when_the_client_falls_behind` test, pause one viewer and let the other drain each burst. The fast viewer and log must match the entire output byte for byte. Check that `tail` reports the missing prefix and the slow viewer gets a `GAP`, the final screen and exit code 37.
- **Reconnect after exit.** Run `pnpm -C web/packages/clankermux exec vitest run test/client/worker.test.ts`. When the replacement snapshot includes the exit, the viewer must show the result again after reconnect. Resuming past the final marker would leave it waiting for an `EXITED` that never comes.

## Gotchas

A pipe cannot prove TTY input handling or mode restoration. Check that the child still runs after a detach. An End action hangs up the program. A viewport update may be coalesced. Wait for the observed dimensions before measuring the next change.

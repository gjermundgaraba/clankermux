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
- **Detach locally.** Send Ctrl+A then `d` to the driver. Its process must exit with code zero. Check that the nested terminal remains available with no attachments.
- **Watch and detach remotely.** Launch `attach --read-only` in another PTY. Check for `native-42` from the snapshot, send `viewer-42` directly to the inner session and wait for live viewer output. Use the inspected channel for `detach`. Require the viewer to exit and the inner process to keep running without attachments.
- **Check independent PTY behavior.** Run `cargo test -p clankermux --test cli` for terminal reset, literal detach prefix, clipped repaint, reconnect, signals and exits.
- **Share and resize.** Run `cargo test -p server --test attachments`. Check both viewers, all three policies, the channel that owns size and the effect of closing one channel. Remote detach must close only the selected attachment.
- **Resume.** Run `cargo test -p server --test attach`. Check retained output, an expired cursor, a slow viewer and a fresh snapshot. Compare with the lost-connection browser test in the [demo recipe](browser.md).

## Gotchas

A pipe cannot prove TTY input handling or mode restoration. Check that the child still runs after a detach. An End action hangs up the program. A viewport update may be coalesced. Wait for the observed dimensions before measuring the next change.

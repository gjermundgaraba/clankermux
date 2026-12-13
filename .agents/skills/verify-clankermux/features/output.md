# Input, output and search

A user sends terminal input, waits for observable output and reads either the current display, scrollback, the last command or a range of the output stream.

## Sub-features

- `output-input` covers text, Enter, named keys, paste and raw bytes.
- `output-read` covers screen, history, last command, formatting and changed output.
- `output-cursor` covers tail paging, offsets, gaps and follow mode.
- `output-wait` covers literal and regular expression search, quiet, prompt, timeout and cancellation.

## How to get to it (user POV)

Use `send`, `send --keys`, `send --paste`, `send --bytes`, `read`, `tail`, `tail --follow` and `wait`, or type into an [attached terminal](attachments.md). [Control clients](clients.md) expose the same requests. The browser also accepts typed and composed input.

## Driving it with verify.mjs

**Preconditions**

Run `"$verify" output`. The runner disables PTY echo, emits an OSC 133 command with styled `ready` output, then starts `/bin/cat`.

- **Read the prior command.** Wait for the command end marker. Require `read --scope last_command` to return one `ready` line. Repeat the unchanged screen read and compare the complete reply.
- **Type and match.** Send `proof-42` with Enter and `--wait-match 'proof-[0-9]+'`. The wait must return the exact text. The next screen must include it at a later offset.
- **Compare representations.** Read history as text, VT and HTML. Both lines must survive. Confirm a VT control sequence and an HTML container. Tail from the saved offset must return exactly one new line and the new offset.
- **Exercise failure.** A wait for the absent string with `--timeout 100ms` must exit 124.
- **Compare input bytes.** A second PTY enables bracketed paste in raw mode. Pipe bytes `00 ff` into `send --bytes`, then run `send --paste x`. Check the receiving program's hex dump for the exact two bytes followed by `ESC [ 200 ~`, `x` and `ESC [ 201 ~`.
- **Check the other entry points.** Run `cargo test -p server --test read --test wait --test control --test limits`, `cargo test -p clankermux --test cli` and the client recipes. Check split characters, alternate screen, wrapped rows, escape stripping, paging, frame limits, binary input, cancelled waits and prompt recognition. A zero-width match on an empty stream must report offset zero. An oversized match must return `limit_exceeded` and leave the session inspectable.
- **Split input.** In the CLI suite, reject a bad pattern before writing any bytes. A valid wait must see output from the first chunk of a long paste at offset zero. If the queue refuses a bracketed paste, the following Enter must never reach the program.
- **Page through controls.** Run `cargo test -p server --lib read::tests`. Concatenating pages must yield the same text as filtering the entire stream, even across split escape sequences. A progress line ending in CR and a clear-line sequence followed by LF in the next read must emit just one newline.
- **Close a blocked PTY.** In the control suite, end a kept session while input is blocked. Confirm that the pending send fails, the PTY handle is released and the final screen remains readable.

## Gotchas

CLI `wait --match` uses a Rust regular expression and starts at the current output cursor. For literal search, use the control method `wait` with `until.output.text`. Supply `after` to search from an earlier cursor.

Without OSC 133, a valid last-command result is unavailable. A raw line may produce both local echo and program output. Tail offsets are bytes in the original stream. Use the returned cursor even when formatting or escape removal changes displayed length.

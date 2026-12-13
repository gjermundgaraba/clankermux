# Shared browser terminal

A user chooses a session in the demo, opens the same terminal in another viewer, types, changes appearance and manages sessions without leaving the page.

## Sub-features

- `browser-open` connects through the Session picker or a direct session URL.
- `browser-share` mirrors input between viewers and drops the attachment on close.
- `browser-appearance` changes colour scheme and redraws styled output.
- `browser-lifecycle` creates, ends and removes sessions.
- `browser-input` covers keyboard protocols, composition, selection, clipboard, scrollback, mouse and reconnect.

## How to get to it (user POV)

The demo accepts `?ws=` with the server's WSS URL and optionally `session=` with a full ID. The page exposes Session, New session, End, Remove and Colour scheme. Click the terminal canvas to focus. The browser library also mounts terminals in a host page through `connect` and `client.mount`.

## Driving it with verify.mjs and Playwright

**Preconditions**

Run `"$verify" browser` after the demo build. Chromium, local TLS support and the account's interactive shell must work. The runner starts one kept `shared-proof` session tagged by ID.

- **Choose.** Wait for `connected, no session`. Select the session ID through the combobox named `Session`. Wait for `connected, running` and confirm the URL has the same ID. The placeholder must be disabled so it cannot hide the active session. Inspect `selected.png`.
- **Share.** Open that URL in a second browser context. Wait for two attachments. Click `#screen` in the second viewer, type `shared-42` and press Enter. Require both echo lines in the CLI screen. Match the first viewer's dimensions to `inspect` and wait for two identical, nonblank rows on the canvas. Inspect `shared.png` for the exact text on both lines. Close the peer and verify one attachment remains.
- **Change scheme.** Choose `dark` in `Colour scheme`. Wait for the root scheme to change and for both rows to appear on the new page background. Confirm `dark.png` shows the same text with a darker background.
- **Manage.** Choose End. Wait for the CLI status and selected option to show `exited`. Inspect `exited.png`. Choose Remove and check the option and CLI row disappear. Choose New session. Confirm a different running ID via `inspect` and `new-session.png`. End it and wait for automatic removal. Require an empty list and inspect `empty.png`.
- **Reconnect.** Run `pnpm -C web/packages/clankermux exec vitest run test/client/link.test.ts`. Confirm that a reconnect to the same engine retains the attachment, an engine change replaces it and an unmounted terminal ignores later events. In the worker suite below, interrupt paging at initial connection and after an event gap. Require the full session list after reconnect and one delivery of each event.
- **Interrupt a paste.** Run `pnpm -C web/packages/clankermux exec vitest run test/client/worker.test.ts` and `cargo test -p server --test wait a_paste_is_bracketed`. Check that each accepted chunk is valid UTF-8, the server closes its paste brackets and switching sessions discards the remaining paste and queued keys.
- **Check library paths.** Run `pnpm -C web/apps/client exec vitest run test/browser.test.ts` for shared connections, link loss and restart, keyboard, IME, copy, mouse tracking, focus, waits and visibility. A throwing scroll listener must leave the next frame able to draw. In the package suite in `just check`, confirm that unmount frees selection handles, a block cursor never reveals hidden text and a dim glyph leaves the next background opaque.

## Gotchas

The application renders text into a canvas. A DOM search cannot prove the echo was drawn. Use the screenshots and a separate CLI read. The default shell uses automatic removal with a ten-second grace period. A ten-second deadline was too short to observe it. The journey waits for the option to disappear with a 25-second bound. The local test certificate does not establish public trust.

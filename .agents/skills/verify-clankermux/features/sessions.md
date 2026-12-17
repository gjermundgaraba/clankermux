# Session lifecycle

A user starts a program, locates its session, changes its label and terminal size, and decides what remains when the program exits.

## Sub-features

- `session-target` resolves a full ID, either end of the ID and a case-insensitive label.
- `session-geometry` changes the label, width, height and size policy.
- `session-exit` separates ending, retaining and deleting a session from waiting for a child.
- `session-config` covers the daemon's output limits, session logs, removal grace period and protected environment.

## How to get to it (user POV)

Use `create`, `list`, `inspect`, `label`, `resize`, `signal`, `end`, `wait --exit` and `remove`. Inside a session, the CLI can use the inherited socket and session. The [browser demo](browser.md) also has New session, End and Remove. Operators configure the daemon with `serve --ring`, `--scrollback`, `--log-dir`, `--remove-grace-ms` and `--preserve-env`.

## Driving it with verify.mjs

**Preconditions**

Use a clean launch with `/bin/cat` and `/bin/sh`. Run `"$verify" sessions`.

- **Choose a target.** The runner creates a kept `source` session. Compare the ID from creation with `inspect -s SOURCE` and the first six characters of the ID. Rename to `renamed` and confirm via the final six characters.
- **Resize.** `resize -s renamed 96x32 --policy fixed` must change both dimensions and the policy in the independent `api call inspect` reply.
- **Signal and remove.** Send `signal -s "$id" KILL` to the kept test process. Require `wait --exit` to return 137 and `inspect` to show signal `KILL`. Remove the session. Require absence from `list` and exit code 3 when inspecting the removed ID.
- **Propagate an exit.** `create --wait` runs a shell that exits 7. The CLI must return 7.
- **Check remaining paths.** Run `cargo test -p clankermux --test cli`. Check the signal exit, ambiguous selection, inherited default, usage, unavailable server and cancellation cases. Include the browser journey if the shared lifecycle changed.
- **Check daemon settings.** In that suite, `serve_configures_ring_and_scrollback` checks advertised limits, truncated output and invalid settings. `log_survives_session_removal_and_protected_environment_wins` checks that the daemon protects its state directory, passes through a custom variable and publishes the exit marker by the time the exit wait returns. A failed create must leave no log. After `session_removed`, verify `record` returns exit 7 and `AB` for the last three bytes (A, bell, B), then refuses a shortened log.
- **Simulate a failed log write.** Run `cargo test -p clankermux --test cli a_short_log_is_never_published_as_complete`. The child should deliver 8,004 bytes to the live session. The file size limit should cut the log short and prevent the exit marker from appearing.

- **Run commands.** Use `cargo test -p clankermux --test cli commands_`. Run a prompt with `interactive: true` and an ordinary command together. Only the prompt is listed. Send an answer and check independent `follow` reads before and after restart. Shortening a log must not turn a known exit into an unknown one. Exercise ordinary exit with a background child and explicit `stop` in both modes. No child may write its delayed marker.

## Gotchas

Default sessions are removed after a grace period. The kept session must still be inspectable after exit. Use the actual ID from this run. A prefix or suffix shorter than four characters is insufficient.

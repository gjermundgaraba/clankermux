# Clankermux verification map

Choose the rows touched by the change and run the commands in each linked recipe. Each ID ties an entry point to an observable outcome. A green CLI journey alone cannot establish browser or native attachment behavior.

| Feature | Live journey | Additional coverage |
|---|---|---|
| [Session lifecycle](sessions.md) | `sessions` | Target resolution, child exit codes, signals, logging, environment and retention limits |
| [Input, output and search](output.md) | `output` | Keys, paste, raw bytes, output cursors, prompt waits and cancellation |
| [Status and events](status.md) | `status` | Replay, attention, acknowledgements and retention |
| [Restart and recovery](restore.md) | `restore` | Graceful stop, abrupt loss, saved data and missing generations |
| [Shared browser terminal](browser.md) | `browser` | Demo controls, live mirroring, reconnect, clipboard, input and redraw |
| [Native and shared attachments](attachments.md) | `attach`, `sessions` and `browser` | Native PTY, detach, sizing, read-only clients, gaps and resume |
| [Control clients and carriers](clients.md) | `doctor` and `browser` | CLI and npm notices, CLI catalog, Node Unix socket, TCP, WSS, proxy policy and SSH relay |

## Starting state

Follow [Launch](../SKILL.md#launch) first. Run commands from the repository root. In a new shell, set `verify=.agents/skills/verify-clankermux/scripts/verify.mjs`. `"$verify" doctor` must pass. Every invocation makes new private instances and data. Labels, IDs and keyboard targets belong only to that run. The native and web integration suites in `just check` start their own fixtures.

## Proof

Record the feature ID, entry point, command, action and independent outcome. Keep the runner's evidence directory. Save the relevant `just check` output for paths that use its harnesses. For a focused rerun, confirm a nonzero count of matching tests. A shared socket, a carried-over fixture, a missing browser or a skipped test invalidates that path. State what was unverified and why.

Treat `sessions`, `output`, `status`, `restore`, `attach` and `browser` as the six release-binary journeys. `"$verify" all` covers those six. Also run the listed suites through `just check` for a full local pass. When modifying a feature, add its user entry points, proof and failure conditions here and in its recipe.

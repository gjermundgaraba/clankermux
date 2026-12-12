---
name: review-findings
description: "How an agent decides what to do with review findings it receives, from a review subagent, or bot or human comments on a pull request. Load it when findings arrive, before acting on any of them. Not for doing a review."
---

# Review findings

Check each claim against the code and the requested outcome. Apply the `architecture` skill's corner-case rule yourself, even when reviewers agree. Drop cases it rules out before ranking findings, proposing fixes, filing issues or reporting back. Reject tests AGENTS.md's test rule excludes.

Prefer a simpler design that removes the problem. Take a simplification backed by evidence unless you can say why it would make the design worse. A reviewer's label or the size of a refactor alone is no reason to reject a finding.

When AGENTS.md's "Questions for the user" makes a finding the user's call, that rule holds for what this change already built too. Keep unrequested product decisions out of the change. Follow `asking-the-user` for decisions that affect the requested outcome and respect the PR’s intended stopping point.

Fix accepted design or architecture problems in the change when they fit. For larger ones, describe the follow-up and use `issue-tracking` if authorized to file it.

Summarize accepted fixes in one line. Explain material disagreements and notable design choices. Answer human and bot comments on the PR as `landing-a-change` says.

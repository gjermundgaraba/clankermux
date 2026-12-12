# Handoff

The agent doing the work owns the result. A reviewer sends findings back to that agent using the [reviewer guide](reviewers.md). Keep the original request and any scope changes available throughout the work.

## A spec review brief

Use [ticket-spec](skills/ticket-spec/SKILL.md). Give each reviewer the same context.

- The repository, intended base revision and review skill, either `spec-review` or `long-term-review`.
- The issue key, title, acceptance criteria and spec link or draft text.
- The requester's own words, affected paths and relevant neighboring tickets.

Use [landing-a-change](skills/landing-a-change/SKILL.md) for a built branch. Include the actual base, head and proof for the changed paths.

## When to report

Report the reviewed design and open decisions before implementation when a spec is needed. Report the result when the requested work is complete. Surface blockers and failed checks that change the plan as they arise.

## The report

Lead with the outcome and link the spec or PR if there is one. Briefly explain any decision made without explicit guidance, why a small change skipped a spec, material review findings and the checks run. Give the command and failure for any missing proof. Name any unfinished work.

State whether the PR is a draft, ready for review or merged. For a merge, give the destination and merge commit. Report releases and downstream rollout separately when requested.

## Who merges

Follow the requester's scope. Opening or updating a PR leaves it open. Keep a draft a draft until the requester authorizes changing its status or merging it. A merge into an integration branch leaves its parent PR open.

---
name: spec-review
description: "How to review a ticket's spec against the principles in `.agents/principles.md`, the requester's words and the repository's rules, and report ranked findings without editing. Load it when you are asked to review a spec. Not for writing a spec, which is `ticket-spec`, or for reviewing code."
---

# Spec review

Read the spec, the issue and the code the spec changes, load the `architecture` skill, don't edit the spec or the code, and check the spec against each principle in `.agents/principles.md`, the requester's words, AGENTS.md and the repository's other skills. Check the future the spec names for principle 2 against the open issues in the tracker yourself.

Apply principle 3 to the spec's promises too. When a promise goes beyond the requested outcome, consider narrowing it before recommending extra machinery to keep it.

Report what is wrong, what is missing and what is more complex than it needs to be, naming the principle for each finding. Under questions only the user can answer, include any call the spec decides itself that AGENTS.md's "Questions for the user" gives them, and any break that loses saved terminal data or active work.

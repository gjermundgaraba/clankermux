# Design principles

Use these to choose between designs that meet the requested outcome. The [architecture skill](skills/architecture/SKILL.md) covers how to apply them.

1. **Minimize what a maintainer must understand.** Count the parts, states, settings, copies and exceptions across the whole system. A shared implementation can be simpler even when the diff is larger.
2. **Build composable primitives.** Look for an existing path that can serve the next variant. Check concrete upcoming work in related issues and the requester's plans. Name the issue that would force a redesign before adding generality for it. Keep agent judgment in skills.
3. **Keep rare cases in proportion.** Show how an ordinary user would encounter the failure and what it would cost. Accept simple behavior in unlikely cases unless a [hard boundary](../AGENTS.md#rules-the-design-relies-on) is at stake. A reproducible violation of isolation, memory safety or data integrity matters even when rare.
4. **Allow churn and preserve data.** Change both sides of a contract when doing so makes the system simpler. Check consumers, active work and stored sessions before removing a path. Avoid speculative compatibility layers. Identify any risk of data loss or interrupted work and get a decision before taking it.
5. **Include the refactor.** When an existing design makes a feature harder, put the simplifying refactor in the spec. Carry it through callers, generated artifacts, tests and documentation.
6. **Keep critical paths simple.** Challenge each new state, setting or branch in the [rules the design relies on](../AGENTS.md#rules-the-design-relies-on). Look for a design that removes complexity there. Measure latency and resource claims on the affected workload.

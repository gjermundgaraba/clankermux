import assert from "node:assert/strict";
import path from "node:path";

import { connectControl } from "../../src/control/index.ts";
import { serve } from "../client/server.ts";
import type { Served } from "../client/server.ts";
import { WsTransport } from "../client/ws.ts";

const servers: Served[] = [];
async function launch(binary: string) {
  const server = await serve({ binary });
  servers.push(server);
  const client = await connectControl(
    await WsTransport.connect(server.wsUrl!, {
      headers: { "X-Clankermux-Access": "control" },
      perMessageDeflate: false,
    })
  );
  const { id } = await client.create({
    argv: ["/bin/sh", "-c", "seq 1 10000; echo READY; exec cat"],
  });
  const ready = await client.wait(
    id,
    { output: { text: "READY" } },
    { after: { offset: 0, marker: 0 }, timeout_ms: 10_000 }
  );
  assert.equal(ready.reason, "matched");
  const history = () => client.read(id, { scope: "history" });
  assert.equal((await history()).text.length, 48_900);
  return { client, id, history, samples: [] as number[] };
}

try {
  const builds = [
    ...(process.env.BASELINE ? [path.resolve(process.env.BASELINE)] : []),
    path.resolve("target/release/clankermux"),
  ];
  const runs: Awaited<ReturnType<typeof launch>>[] = [];
  for (const binary of builds) {
    runs.push(await launch(binary));
  }
  const reversed = runs.toReversed();
  console.log(
    "\n## WebSocket control (µs)\n\n| Build | Operation | Samples | p50 | p95 | p99 |\n| --- | --- | --- | --- | --- | --- |"
  );
  for (const [name, n] of [
    ["inspect", 16_000],
    ["history", 10_000],
    ["history after label", 1500],
  ] as const) {
    for (let i = 0; i < n + 200; i++) {
      for (const { client, id, history, samples } of i % 2 === 0
        ? runs
        : reversed) {
        if (name === "history after label") {
          await client.label(id, `label-${i}`);
        }
        const start = performance.now();
        const result =
          name === "inspect" ? await client.inspect(id) : await history();
        const elapsed = performance.now() - start;
        if ("text" in result) {
          assert.equal(result.text.length, 48_900);
        } else {
          assert.equal(result.id, id);
        }
        if (i >= 200) {
          samples.push(elapsed * 1000);
        }
      }
    }
    for (const [i, run] of runs.entries()) {
      const samples = run.samples.toSorted((a, b) => a - b);
      const values = [
        (samples[n / 2 - 1]! + samples[n / 2]!) / 2,
        samples[n * 0.95 - 1]!,
        samples[n * 0.99 - 1]!,
      ];
      console.log(
        `| ${i === runs.length - 1 ? "current" : "baseline"} | ${name} | ${n} | ${values.map((x) => x.toFixed(1)).join(" | ")} |`
      );
      run.samples = [];
    }
  }
  for (const { client } of runs) {
    client.close();
  }
} finally {
  for (const server of servers) {
    await server.stop();
  }
}

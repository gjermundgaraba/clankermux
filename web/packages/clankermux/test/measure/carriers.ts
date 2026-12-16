import assert from "node:assert/strict";
import path from "node:path";

import {
  Connection,
  ControlClient,
  UnixSocketTransport,
  hello,
} from "../../src/control/index.ts";
import { ENGINE } from "../../src/engine/pin.ts";
import type { Frame } from "../../src/proto/index.ts";
import { FrameType, parseOutput } from "../../src/proto/index.ts";
import { serve } from "../client/server.ts";
import { WsTransport } from "../client/ws.ts";

const readyText = "READY";
const server = await serve({
  binary: path.resolve("target/release/clankermux"),
  log: true,
});
const carriers = Object.entries({
  Unix: () => UnixSocketTransport.connect(server.socket),
  WebSocket: () =>
    WsTransport.connect(server.wsUrl!, {
      headers: { "X-Clankermux-Access": "control" },
      perMessageDeflate: false,
    }),
});
const results = new Map<string, number[]>();

function record(name: string, samples: number[]) {
  const previous = results.get(name) ?? [];
  previous.push(...samples);
  results.set(name, previous);
}

async function echoes(client: ControlClient, session: string, name: string) {
  const conn = client.connection;
  let received = readyText.length;
  const frames = new ReadableStream<Frame>({
    start(controller) {
      client.onEnd((error) => {
        controller.error(error);
      });
      conn.open(1, { session, read_only: false }, (frame) => {
        controller.enqueue(frame);
      });
    },
  }).getReader();
  for (;;) {
    const { value } = await frames.read();
    assert.ok(value);
    if (value.header.type === FrameType.SnapshotEnd) {
      break;
    }
    assert.ok(
      [FrameType.Attached, FrameType.Snapshot, FrameType.SnapshotReady].some(
        (type) => type === value.header.type
      )
    );
  }
  for (const [operation, bytes, count] of [
    ["back-to-back echo", Buffer.from("#"), 250],
    ["48 KiB echo", Buffer.from("0123456789abcdef".repeat(3072)), 25],
  ] as const) {
    const samples: number[] = [];
    for (let i = 0; i < count + 10; i++) {
      let remaining = bytes;
      const start = performance.now();
      conn.send(FrameType.Input, 1, bytes);
      while (remaining.length) {
        const { value } = await frames.read();
        assert.ok(value);
        assert.equal(value.header.type, FrameType.Output);
        const output = parseOutput(value.payload);
        assert.ok(output);
        assert.equal(output.offset, received);
        assert.ok(
          output.bytes.length &&
            remaining.subarray(0, output.bytes.length).equals(output.bytes)
        );
        received += output.bytes.length;
        remaining = remaining.subarray(output.bytes.length);
      }
      if (i >= 10) {
        samples.push(performance.now() - start);
      }
    }
    record(`${name} ${operation}`, samples);
  }
}

try {
  for (const [name, transport] of [...carriers, ...carriers.toReversed()]) {
    const open = async () =>
      new ControlClient(
        await Connection.connect(await transport(), hello("measure", ENGINE))
      );
    const client = await open();
    try {
      const { id } = await client.create({
        argv: [
          "/bin/sh",
          "-c",
          `stty raw -echo && printf ${readyText} && exec cat`,
        ],
      });
      const ready = await client.wait(
        id,
        { output: { text: readyText } },
        { after: { offset: 0, marker: 0 }, timeout_ms: 10_000 }
      );
      assert.equal(ready.reason, "matched");
      for (const [operation, fresh, n] of [
        ["connect and inspect", true, 50],
        ["inspect", false, 1000],
      ] as const) {
        const samples: number[] = [];
        for (let i = 0; i < n + 20; i++) {
          const start = performance.now();
          const control = fresh ? await open() : client;
          const session = await control.inspect(id);
          const elapsed = performance.now() - start;
          if (fresh) {
            control.close();
          }
          assert.equal(session.id, id);
          if (i >= 20) {
            samples.push(elapsed);
          }
        }
        record(`${name} ${operation}`, samples);
      }
      await echoes(client, id, name);
      await client.signal(id, "KILL");
    } finally {
      client.close();
    }
  }
  console.log(
    "\n## Carrier latency (ms)\n\n| Operation | Samples | p50 | p95 | p99 |\n| --- | --- | --- | --- | --- |"
  );
  for (const [name, samples] of results) {
    samples.sort((a, b) => a - b);
    const values = [0.5, 0.95, 0.99].map((q) =>
      samples[Math.ceil(samples.length * q) - 1]!.toFixed(4)
    );
    console.log(`| ${name} | ${samples.length} | ${values.join(" | ")} |`);
  }
} finally {
  await server.stop();
}

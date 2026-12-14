import assert from "node:assert/strict";
import { statSync } from "node:fs";
import path from "node:path";
import { setTimeout as pause } from "node:timers/promises";

import { Connection, connectSocket, hello } from "../../src/control/index.ts";
import { ENGINE } from "../../src/engine/pin.ts";
import { FrameType, parseOutput } from "../../src/proto/index.ts";
import type { ErrorMessage } from "../../src/proto/index.ts";
import { serve } from "../client/server.ts";
import { WsTransport } from "../client/ws.ts";

const producer = String.raw`import os, threading, tty
tty.setraw(0)
block = (b'x' * 62 + b'\r\n') * 1024
def flood():
    for _ in range(1024): os.write(1, block)
    os.write(1, b'@')
os.write(1, b'READY')
while True:
    key = os.read(0, 1)
    if not key: break
    if key == b'!': threading.Thread(target=flood).start()
    else: os.write(1, key)`;

const probe = "#".codePointAt(0)!;
const end = "@".codePointAt(0)!;
const bytesPerFlood = 64 * 1024 * 1024;

function receive(
  conn: Connection,
  session: string,
  ready: () => void,
  echo?: () => void
) {
  return new Promise<boolean>((resolve, reject) => {
    let received = 0;
    let probes = 0;
    conn.onEnd = reject;
    conn.open(1, { session, read_only: !echo }, ({ header, payload }) => {
      switch (header.type) {
        case FrameType.SnapshotEnd: {
          ready();
          break;
        }
        case FrameType.Gap: {
          conn.release(1);
          resolve(false);
          break;
        }
        case FrameType.Error: {
          const error = JSON.parse(
            new TextDecoder().decode(payload)
          ) as ErrorMessage;
          if (error.code === "too_slow") {
            resolve(false);
          } else {
            reject(new Error(error.message));
          }
          break;
        }
        case FrameType.Output: {
          const output = parseOutput(payload);
          if (!output || output.offset !== "READY".length + received) {
            reject(new Error("unexpected output offset"));
            return;
          }
          const { bytes } = output;
          received += bytes.length;
          for (
            let i = bytes.indexOf(probe);
            i >= 0;
            i = bytes.indexOf(probe, i + 1)
          ) {
            probes++;
            echo?.();
          }
          if (bytes.includes(end)) {
            conn.release(1);
            if (received - probes !== bytesPerFlood + 1) {
              reject(new Error("incomplete flood"));
              return;
            }
            resolve(true);
          }
          break;
        }
        case FrameType.Attached:
        case FrameType.Snapshot:
        case FrameType.SnapshotReady: {
          break;
        }
        default: {
          reject(new Error(`unexpected frame: ${header.type}`));
        }
      }
    });
  });
}

async function run(binary: string, viewers: number, log: boolean) {
  const server = await serve({ binary, log });
  const connections: Connection[] = [];
  let timer: NodeJS.Timeout | undefined;
  try {
    const control = await connectSocket(server.socket);
    connections.push(control.connection);
    const { id } = await control.create({ argv: ["python3", "-c", producer] });
    const ready = await control.wait(
      id,
      { output: { text: "READY" } },
      { after: { offset: 0, marker: 0 }, timeout_ms: 10_000 }
    );
    assert.equal(ready.reason, "matched");
    for (let i = 0; i <= viewers; i++) {
      const transport = await WsTransport.connect(server.wsUrl!, {
        headers: { "X-Clankermux-Access": i === 0 ? "interact" : "watch" },
        perMessageDeflate: false,
      });
      connections.push(
        await Connection.connect(transport, hello("measure", ENGINE))
      );
    }
    const clients = connections.slice(1);
    const writer = clients[0]!;
    let pending = 0;
    let start = 0;
    const idle: number[] = [];
    const echoes: number[] = [];
    let attached = 0;
    const ping = () => {
      if (!pending && !writer.closed) {
        pending = performance.now();
        writer.send(FrameType.Input, 1, Buffer.from("#"));
      }
    };
    const begin = () => {
      if (++attached === clients.length) {
        timer = setInterval(ping, 6);
      }
    };
    const echo = () => {
      const elapsed = performance.now() - pending;
      pending = 0;
      if (start) {
        echoes.push(elapsed);
        return;
      }
      idle.push(elapsed);
      if (idle.length === 65) {
        clearInterval(timer);
        start = performance.now();
        writer.send(FrameType.Input, 1, Buffer.from("!"));
        timer = setInterval(ping, 20);
      }
    };
    const complete = await Promise.all(
      clients.map((conn) =>
        receive(conn, id, begin, conn === writer ? echo : undefined)
      )
    );
    const elapsed = performance.now() - start;
    clearInterval(timer);
    if (log) {
      const file = path.join(server.logDir, `${id}.log`);
      const deadline = Date.now() + 10_000;
      while (
        statSync(file).size <
        bytesPerFlood + "READY@".length + idle.length + echoes.length
      ) {
        assert.ok(Date.now() < deadline, "short log");
        await pause(10);
      }
    }
    const name = `${clients.length} with log ${log ? "on" : "off"}`;
    if (!complete.every(Boolean)) {
      console.log(`| ${name} | GAP | — | — | — |`);
      return;
    }
    console.log(
      `| ${name} | ${(64_000 / elapsed).toFixed(1)} | ${p95(idle.slice(5))} | ${echoes.length} | ${p95(echoes)} |`
    );
  } finally {
    clearInterval(timer);
    for (const conn of connections) {
      conn.close();
    }
    await server.stop();
  }
}
function p95(samples: number[]) {
  assert.ok(samples.length > 0);
  samples.sort((a, b) => a - b);
  return samples[Math.ceil(samples.length * 0.95) - 1]!.toFixed(2);
}

console.log(
  "\n## WebSocket flood (64 MiB, 1 MiB ring)\n\n| Clients | MiB/s | Idle p95 ms | Busy echoes | Busy p95 ms |\n| --- | --- | --- | --- | --- |"
);
for (const [viewers, log] of [
  [0, false],
  [0, true],
  [2, false],
] as const) {
  await run(path.resolve("target/release/clankermux"), viewers, log);
}

import { spawn } from "node:child_process";
import { existsSync, mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

import { UnixSocketTransport } from "../../src/control/index.ts";
import { listeningOn } from "./listening.ts";

const here = fileURLToPath(new URL(".", import.meta.url));
export interface Served {
  socket: string;
  logDir: string;
  wsUrl: string | undefined;
  stop(): Promise<void>;
}

export async function serve(
  ws?: { origin: string } | { binary: string; log?: boolean }
): Promise<Served> {
  const proxy = ws !== undefined && "binary" in ws;
  const binary = proxy
    ? ws.binary
    : `${here}../../../../../target/debug/clankermux`;
  if (!existsSync(binary)) {
    throw new Error(`${binary} is missing: run cargo build first`);
  }
  const dir = mkdtempSync(path.join(tmpdir(), "cmx-"));
  const socket = path.join(dir, "sock");
  const tls = `${here}fixtures/tls/`;
  const logDir = path.join(dir, "logs");
  const carrier = proxy
    ? [
        "--proxy-port",
        "0",
        "--ring",
        "1MiB",
        ...(ws.log === true ? ["--log-dir", logDir] : []),
      ]
    : ws
      ? [
          "--ws",
          "127.0.0.1:0",
          "--origin",
          ws.origin,
          "--tls-cert",
          `${tls}cert.pem`,
          "--tls-key",
          `${tls}key.pem`,
        ]
      : [];
  const server = spawn(binary, ["--socket", socket, "serve", ...carrier], {
    stdio: ["ignore", "ignore", "pipe"],
    timeout: proxy ? 180_000 : 0,
    env: { ...process.env, XDG_STATE_HOME: path.join(dir, "state") },
  });
  const stop = async () => {
    if (
      server.exitCode === null &&
      server.signalCode === null &&
      server.pid !== undefined
    ) {
      await new Promise((resolve) => {
        server.once("exit", resolve);
        server.kill();
      });
    }
    rmSync(dir, { recursive: true, force: true });
  };
  server.stderr.on("data", (chunk: Buffer) => {
    process.stderr.write(chunk);
  });
  try {
    const wsUrl = ws
      ? await listeningOn(server.stderr, proxy ? "ws" : "wss")
      : undefined;
    const deadline = Date.now() + 10_000;
    for (;;) {
      try {
        (await UnixSocketTransport.connect(socket)).close();
        return { socket, logDir, wsUrl, stop };
      } catch {
        if (Date.now() > deadline) {
          throw new Error("server did not listen");
        }
        await new Promise((resolve) => {
          setTimeout(resolve, 20);
        });
      }
    }
  } catch (error) {
    await stop();
    throw error;
  }
}

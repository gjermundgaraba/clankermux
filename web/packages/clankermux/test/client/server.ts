import { spawn } from "node:child_process";
import { existsSync, mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

import { UnixSocketTransport } from "../../src/control/index.ts";
import { listeningOn } from "./listening.ts";

const here = fileURLToPath(new URL(".", import.meta.url));
const binary = `${here}../../../../../target/debug/clankermux`;
if (!existsSync(binary)) {
  throw new Error(`${binary} is missing: run cargo build first`);
}

export interface Served {
  socket: string;
  wsUrl: string | undefined;
  stop(): Promise<void>;
}

export async function serve(ws?: { origin: string }): Promise<Served> {
  const dir = mkdtempSync(path.join(tmpdir(), "cmx-"));
  const socket = path.join(dir, "sock");
  const tls = `${here}fixtures/tls/`;
  const carrier = ws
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
    env: { ...process.env, XDG_STATE_HOME: path.join(dir, "state") },
  });
  const stop = async () => {
    if (server.exitCode === null) {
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
  const wsUrl = ws ? await listeningOn(server.stderr) : undefined;
  const deadline = Date.now() + 10_000;
  for (;;) {
    try {
      (await UnixSocketTransport.connect(socket)).close();
      return { socket, wsUrl, stop };
    } catch {
      if (Date.now() > deadline) {
        throw new Error("server did not listen");
      }
      await new Promise((resolve) => {
        setTimeout(resolve, 20);
      });
    }
  }
}

import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";

import { ENGINE } from "../../src/engine/index.ts";
import type { Limits, Session, Welcome } from "../../src/proto/index.ts";

const here = fileURLToPath(new URL(".", import.meta.url));
export const limits = JSON.parse(
  readFileSync(
    `${here}../../../../../crates/proto/vectors/limits.json`,
    "utf-8"
  )
) as Limits;

export function welcome(incarnation: string, engine = "x"): Welcome {
  return {
    version: 2,
    server: { name: "test", version: "0" },
    engine,
    incarnation,
    capabilities: [],
    limits,
  };
}

export function alternateEngine(base = ENGINE): string {
  const version = base.slice("ghostty-vt@".length);
  const last = version.slice(-1);
  return `ghostty-vt@${version.slice(0, -1)}${last === "0" ? "1" : "0"}`;
}

export function wasmWithEngine(
  wasm: Uint8Array,
  engine: string,
  base = ENGINE
): Uint8Array<ArrayBuffer> {
  const from = new TextEncoder().encode(base.slice("ghostty-vt@".length));
  const to = new TextEncoder().encode(engine.slice("ghostty-vt@".length));
  if (from.length !== to.length) {
    throw new Error("replacement engine version must match length");
  }
  const copy = new Uint8Array(new ArrayBuffer(wasm.byteLength));
  copy.set(wasm);
  for (let i = 0; i <= copy.length - from.length; i++) {
    let match = true;
    for (let j = 0; j < from.length; j++) {
      if (copy[i + j] !== from[j]) {
        match = false;
        break;
      }
    }
    if (match) {
      copy.set(to, i);
      i += from.length - 1;
    }
  }
  return copy;
}

export function session(id: string, fields: Partial<Session> = {}): Session {
  return {
    id,
    label: "",
    status: "running",
    argv: [],
    cwd: "",
    cols: 10,
    rows: 3,
    title: "",
    pwd: "",
    on_exit: "keep",
    created_at: "",
    offset: 0,
    marker: 0,
    attachments: [],
    size: { policy: "latest" },
    ...fields,
  };
}

export function output(offset: number, text: string): Uint8Array {
  const bytes = new TextEncoder().encode(text);
  const payload = new Uint8Array(8 + bytes.length);
  new DataView(payload.buffer).setBigUint64(0, BigInt(offset), true);
  payload.set(bytes, 8);
  return payload;
}

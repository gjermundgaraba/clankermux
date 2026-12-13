import { readFileSync, readdirSync } from "node:fs";
import { fileURLToPath } from "node:url";

import { beforeAll, expect, test } from "vitest";

import { Decoder, Engine } from "../../src/engine/index.ts";

const here = fileURLToPath(new URL(".", import.meta.url));
const fixtures = `${here}fixtures/`;
const names = readdirSync(fixtures)
  .filter((f) => f.endsWith(".ghostsnp"))
  .map((f) => f.slice(0, -".ghostsnp".length));
let engine: Engine;
beforeAll(async () => {
  engine = await Engine.load(readFileSync(`${here}../../ghostty-vt.wasm`));
});

const EXPECTED_SIZE: Record<string, [number, number]> = {
  scrollback: [112, 5],
  "scrollback-small": [112, 5],
};

test.each(names)(
  "wasm restores the native encoder's %s snapshot at arbitrary splits",
  (name) => {
    const bytes = readFileSync(`${fixtures}${name}.ghostsnp`);
    const expected = readFileSync(`${fixtures}${name}.txt`, "utf-8");
    for (const piece of [1, 7, bytes.length]) {
      const decoder = new Decoder(engine, bytes.length);
      decoder.setMaxContinuationBytes(1 << 20);
      for (let pos = 0; pos < bytes.length; pos += piece) {
        decoder.push(bytes.subarray(pos, pos + piece));
        if (decoder.ready()) {
          decoder.drainPages();
        }
      }
      expect(decoder.finished(), `${piece}-byte pieces`).toBe(true);
      const term = decoder.release()!;
      expect([term.cols, term.rows]).toEqual(EXPECTED_SIZE[name] ?? [20, 5]);
      expect(term.formatPlain()).toBe(expected);
      if (name === "basic") {
        expect(term.title).toBe("fixture");
        expect(term.scrollbackMaxBytes).toBe(10_000);
      } else if (name === "history") {
        expect(term.scrollbackMaxBytes).toBe(10 * 1024 * 1024);
      } else if (name === "continuation") {
        term.write(new TextEncoder().encode("1mred"));
        expect(term.formatPlain()).toBe("partialred");
      }
      term.free();
    }
  }
);

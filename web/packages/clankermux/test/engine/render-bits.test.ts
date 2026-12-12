import { readFileSync } from "node:fs";

import { beforeAll, describe, expect, test } from "vitest";

import { Engine, RenderState } from "../../src/engine/index.ts";
import type { BitField } from "../../src/engine/index.ts";

const wasm = readFileSync(new URL("../../ghostty-vt.wasm", import.meta.url));
let engine: Engine;
let original: Engine;
const utf8 = (text: string) => new TextEncoder().encode(text);
const readBigBits = (e: Engine, ptr: number, field: BitField): number =>
  Number(
    (e.view.getBigUint64(ptr, true) >> BigInt(field.lsb)) &
      ((1n << BigInt(field.width)) - 1n)
  );

beforeAll(async () => {
  engine = await Engine.load(wasm);
  original = await Engine.load(wasm);
  original.readBits = (ptr, field) => readBigBits(original, ptr, field);
});

test("packed fields match the 64-bit reader at every word boundary and width", () => {
  engine.scratch(8, (ptr) => {
    for (const value of [
      0n,
      0xff_ff_ff_ff_ff_ff_ff_ffn,
      0x80_00_00_00_80_00_00_00n,
      0x12_34_56_78_ab_cd_ef_01n,
    ]) {
      engine.view.setBigUint64(ptr, value, true);
      for (let lsb = 0; lsb < 64; lsb++) {
        for (let width = 0; width <= 64 - lsb; width++) {
          const field = { lsb, width };
          expect(
            engine.readBits(ptr, field),
            `${value.toString(16)} at ${lsb}:${width}`
          ).toBe(readBigBits(engine, ptr, field));
        }
      }
    }
  });
});

describe.each([
  [80, 24],
  [160, 50],
  [240, 80],
] as const)("%ix%i", (cols, rows) => {
  test.each([false, true])(
    "frames match the BigInt path (styled=%s)",
    (styled) => {
      const term = engine.terminalNew(cols, rows);
      const oldTerm = original.terminalNew(cols, rows);
      const render = new RenderState(engine);
      const oldRender = new RenderState(original);
      const row = `${(styled ? "\x1B[1;38;2;123;234;45m" : "") + "x".repeat(cols - 1)}\r\n`;
      for (const text of [
        `\x1B[H${row.repeat(rows - 1)}`,
        "\x1B[H\x1B[1;2;3;4;5;7;8;9;53;48;2;10;20;30m漢e\u0301👩‍💻\x1B[0m",
      ]) {
        term.write(utf8(text));
        oldTerm.write(utf8(text));
        expect(render.update(term)).toEqual(oldRender.update(oldTerm));
        render.clean();
        oldRender.clean();
      }
      render.free();
      oldRender.free();
      term.free();
      oldTerm.free();
    }
  );
});

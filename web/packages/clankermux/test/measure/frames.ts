import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

import { Engine, RenderState } from "../../src/engine/index.ts";

const engine = await Engine.load(
  readFileSync(new URL("../../ghostty-vt.wasm", import.meta.url))
);
console.log(
  "\n## WASM write and pack\n\n| Size | Style | Median ms/frame |\n| --- | --- | --- |"
);
for (const [cols, rows] of [
  [80, 24],
  [160, 50],
  [240, 80],
] as const) {
  const plain = "x".repeat(cols);
  const styles = {
    plain,
    uniform: `\x1B[1;38;2;255;100;70m${plain}`,
    dense: "\x1B[1;32mfoo\x1B[2;3;45mbar\x1B[0mx ".repeat(cols / 8),
  };
  for (const [style, line] of Object.entries(styles)) {
    const bytes = new TextEncoder().encode(
      `\x1B[H${Array.from({ length: rows }, () => line).join("\r\n")}`
    );
    const term = engine.terminalNew(cols, rows);
    const state = new RenderState(engine);
    const batch = (n: number) => {
      let count = 0;
      const start = performance.now();
      for (let i = 0; i < n; i++) {
        term.write(bytes);
        count += state.takePackedFrame(term).lines.length;
      }
      const elapsed = performance.now() - start;
      assert.equal(count, rows * n);
      return elapsed / n;
    };
    batch(20);
    const samples = Array.from({ length: 9 }, () =>
      batch(Math.max(6, Math.round(100_000 / (cols * rows))))
    );
    samples.sort((a, b) => a - b);
    console.log(`| ${cols}×${rows} | ${style} | ${samples[4]!.toFixed(3)} |`);
    state.free();
    term.free();
  }
}

import { CanvasRenderer } from "@gjermundgaraba/clankermux/renderer";

import {
  Engine,
  RenderState,
} from "../../../../packages/clankermux/src/engine/index.ts";

export async function render() {
  const engine = await Engine.load(
    await (await fetch("./ghostty-vt.wasm")).arrayBuffer()
  );
  const cols = 132;
  const rows = 42;
  const term = engine.terminalNew(cols, rows);
  const state = new RenderState(engine);
  const canvas = document.createElement("canvas");
  canvas.width = cols * 9;
  canvas.height = rows * 18;
  const ctx = canvas.getContext("2d")!;
  const renderer = new CanvasRenderer(
    ctx,
    {
      cellWidth: 9,
      cellHeight: 18,
      baseline: 14,
      font: "15px monospace",
      boldFont: "bold 15px monospace",
      italicFont: "italic 15px monospace",
      boldItalicFont: "bold italic 15px monospace",
    },
    { cursor: "#aaa" }
  );
  const line = `\x1B[32mINFO\x1B[0m  /workspace/page.ts:108 ✓  \x1B[1;34m${"test12345".repeat(10)}\x1B[0m\r\n`;
  const data = new TextEncoder().encode(line.repeat(rows));
  const pack: number[] = [];
  const draw: number[] = [];
  try {
    for (let i = 0; i < 113; i++) {
      term.write(data);
      const start = performance.now();
      const frame = state.takePackedFrame(term);
      const packed = performance.now();
      renderer.draw(frame);
      const done = performance.now();
      if (frame.lines.length !== rows) {
        throw new Error("incomplete frame");
      }
      ctx.getImageData(0, 0, 1, 1);
      if (i >= 13) {
        pack.push(packed - start);
        draw.push(done - packed);
      }
    }
    return { pack, draw };
  } finally {
    state.free();
    term.free();
  }
}

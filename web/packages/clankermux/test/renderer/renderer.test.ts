import { expect, test } from "vitest";

import { FLAG, NO_COLOR } from "../../src/engine/index.ts";
import type { Cell, Frame, PackedFrame } from "../../src/engine/index.ts";
import { CanvasRenderer } from "../../src/renderer/index.ts";
import type { Context2D, Metrics } from "../../src/renderer/index.ts";

type Op =
  | ["rect", string, number, number, number, number]
  | ["text", string, string, number, number];

class Recording implements Context2D {
  fillStyle = "";
  font = "";
  globalAlpha = 1;
  ops: Op[] = [];
  rectAlpha: number[] = [];
  textAlpha: number[] = [];
  fillRect(x: number, y: number, w: number, h: number): void {
    this.rectAlpha.push(this.globalAlpha);
    this.ops.push(["rect", this.fillStyle, x, y, w, h]);
  }
  fillText(text: string, x: number, y: number): void {
    this.textAlpha.push(this.globalAlpha);
    this.ops.push(["text", this.font, text, x, y]);
  }
  texts(): string[] {
    return this.ops.filter((op) => op[0] === "text").map((op) => op[2]);
  }
}

const metrics: Metrics = {
  cellWidth: 10,
  cellHeight: 20,
  baseline: 15,
  font: "r",
  boldFont: "b",
  italicFont: "i",
  boldItalicFont: "bi",
};
const palette = { cursor: "#0f0" };

const blank = (): Cell => ({
  text: "",
  fg: NO_COLOR,
  bg: NO_COLOR,
  flags: 0,
  underline: 0,
});
const cell = (text: string, extra: Partial<Cell> = {}): Cell => ({
  ...blank(),
  text,
  ...extra,
});
const live = { total: 2, offset: 0, len: 2 };
const frame = (
  lines: Frame["lines"],
  cursor: Frame["cursor"],
  full = false,
  scrollbar = live
): Frame => ({
  cols: 3,
  rows: 2,
  full,
  background: 0x00_00_00,
  foreground: 0xff_ff_ff,
  cursor,
  lines,
  scrollbar,
});

test("a full frame clears, rows draw their cells, and the cursor moves between frames", () => {
  const ctx = new Recording();
  const r = new CanvasRenderer(ctx, metrics, palette);
  r.draw(
    frame(
      [
        {
          y: 0,
          cells: [
            cell("a", { flags: FLAG.BOLD, fg: 0xff_00_00 }),
            cell("漢", { flags: FLAG.WIDE }),
            cell("", { flags: FLAG.SPACER }),
          ],
        },
        { y: 1, cells: [cell("b", { bg: 0x00_00_ff }), cell(" "), blank()] },
      ],
      {
        x: 0,
        y: 1,
        visible: true,
        blinking: false,
        style: "block",
        color: NO_COLOR,
      },
      true
    )
  );
  expect(ctx.ops[0]).toEqual(["rect", "#000000", 0, 0, 30, 40]);
  expect(ctx.ops).toContainEqual(["text", "b", "a", 0, 15]);
  expect(ctx.ops).toContainEqual(["text", "r", "漢", 10, 15]);
  expect(ctx.ops).toContainEqual(["rect", "#0000ff", 0, 20, 10, 20]);
  expect(ctx.ops.slice(-2)).toEqual([
    ["rect", "#0f0", 0, 20, 10, 20],
    ["text", "r", "b", 0, 35],
  ]);
  expect(ctx.texts().filter((t) => t === " ")).toEqual([]);

  ctx.ops = [];
  r.draw(
    frame([{ y: 0, cells: [cell("c"), blank(), blank()] }], {
      x: 2,
      y: 0,
      visible: true,
      blinking: false,
      style: "bar",
      color: 0x00_ff_00,
    })
  );
  expect(ctx.ops[0]).toEqual(["rect", "#000000", 0, 0, 30, 20]);
  expect(ctx.texts()).toEqual(["c", "b"]);
  expect(ctx.ops.at(-1)).toEqual(["rect", "#00ff00", 20, 0, 2, 20]);

  ctx.ops = [];
  r.draw(
    frame(
      [{ y: 1, cells: [cell("x", { flags: FLAG.INVERSE }), blank(), blank()] }],
      {
        x: 2,
        y: 0,
        visible: false,
        blinking: false,
        style: "bar",
        color: 0x00_ff_00,
      }
    )
  );
  expect(ctx.ops).toContainEqual(["rect", "#ffffff", 0, 20, 10, 20]);
  expect(ctx.texts()).toEqual(["x", "c"]);
  expect(
    ctx.ops.filter((op) => op[1] === "#0f0" || op[1] === "#00ff00")
  ).toEqual([]);
  ctx.ops = [];
  r.draw(
    frame([], {
      x: 2,
      y: 0,
      visible: false,
      blinking: false,
      style: "bar",
      color: 0x00_ff_00,
    })
  );
  expect(ctx.ops).toEqual([]);
});

test("faint text leaves backgrounds opaque and the block cursor respects concealed text", () => {
  const ctx = new Recording();
  const renderer = new CanvasRenderer(ctx, metrics, palette);
  const cells = [
    cell("a", { flags: FLAG.FAINT }),
    cell("b", { bg: 0xff_00_00 }),
    cell("c", { flags: FLAG.INVISIBLE }),
  ];
  renderer.draw(
    frame([{ y: 0, cells }], {
      x: 2,
      y: 0,
      visible: true,
      blinking: false,
      style: "block",
      color: NO_COLOR,
    })
  );
  expect(ctx.texts()).toEqual(["a", "b"]);
  expect(ctx.textAlpha).toEqual([0.6, 1]);
  expect(ctx.ops).toContainEqual(["rect", "#ff0000", 10, 0, 10, 20]);
  expect(ctx.rectAlpha.every((alpha) => alpha === 1)).toBe(true);
});

test("a view scrolled back has a mark at the right edge, moved and erased with the rows under it", () => {
  const ctx = new Recording();
  const r = new CanvasRenderer(ctx, metrics, palette);
  const rows = [
    { y: 0, cells: [cell("a"), blank(), blank()] },
    { y: 1, cells: [cell("b"), blank(), blank()] },
  ];
  r.draw(frame(rows, undefined, true, { total: 8, offset: 0, len: 2 }));
  expect(ctx.ops.at(-1)).toEqual(["rect", "#ffffff", 27, 0, 3, 20]);
  expect(ctx.globalAlpha).toBe(1);

  ctx.ops = [];
  r.draw(frame([], undefined, false, { total: 16, offset: 8, len: 2 }));
  expect(ctx.texts()).toEqual(["a"]);
  expect(ctx.ops.at(-1)).toEqual(["rect", "#ffffff", 27, 20, 3, 20]);

  ctx.ops = [];
  r.draw(
    frame([{ y: 1, cells: [cell("c"), blank(), blank()] }], undefined, false, {
      total: 16,
      offset: 8,
      len: 2,
    })
  );
  expect(ctx.texts()).toEqual(["c"]);
  expect(ctx.ops.at(-1)).toEqual(["rect", "#ffffff", 27, 20, 3, 20]);

  ctx.ops = [];
  r.draw(frame([], undefined, false, { total: 16, offset: 8, len: 2 }));
  expect(ctx.texts()).toEqual(["c"]);
  expect(ctx.ops.at(-1)).toEqual(["rect", "#ffffff", 27, 20, 3, 20]);

  ctx.ops = [];
  r.draw(frame([], undefined, false, { total: 16, offset: 14, len: 2 }));
  expect(ctx.texts()).toEqual(["c"]);
  expect(ctx.ops.filter((op) => op[0] === "rect" && op[2] === 27)).toEqual([]);
});

test("selected cells are drawn inverted, and stay so when the cursor leaves their row", () => {
  const ctx = new Recording();
  const r = new CanvasRenderer(ctx, metrics, palette);
  const selected = {
    y: 0,
    cells: [cell("a"), cell("b", { flags: FLAG.INVERSE }), blank()],
    selection: [0, 1] as [number, number],
  };
  r.draw(
    frame(
      [selected, { y: 1, cells: [blank(), blank(), blank()] }],
      {
        x: 2,
        y: 0,
        visible: true,
        blinking: false,
        style: "bar",
        color: NO_COLOR,
      },
      true
    )
  );
  expect(ctx.ops).toContainEqual(["rect", "#ffffff", 0, 0, 10, 20]);
  expect(ctx.ops).not.toContainEqual(["rect", "#ffffff", 10, 0, 10, 20]);
  ctx.ops = [];
  r.draw(
    frame([], {
      x: 0,
      y: 1,
      visible: true,
      blinking: false,
      style: "bar",
      color: NO_COLOR,
    })
  );
  expect(ctx.ops).toContainEqual(["rect", "#ffffff", 0, 0, 10, 20]);
});

test("transferred rows preserve canvas operations and stay cached for cursor and scrollback redraws", () => {
  const normal = new Recording();
  const compact = new Recording();
  const objectRenderer = new CanvasRenderer(normal, metrics, palette);
  const packedRenderer = new CanvasRenderer(compact, metrics, palette);
  const cursor = {
    x: 0,
    y: 1,
    visible: true,
    blinking: false,
    style: "block" as const,
    color: NO_COLOR,
  };
  const rows = [
    {
      y: 0,
      selection: [0, 2] as [number, number],
      cells: [
        cell("漢", { flags: FLAG.WIDE | FLAG.BOLD }),
        cell("", { flags: FLAG.SPACER }),
        cell("e\u0301", { fg: 0xff_00_00, flags: FLAG.ITALIC, underline: 2 }),
      ],
    },
    {
      y: 1,
      cells: [
        cell("b", { bg: 0x00_00_ff, flags: FLAG.BOLD }),
        blank(),
        blank(),
      ],
    },
  ];
  const first = frame(rows, cursor, true);
  const next = frame(
    [
      {
        y: 1,
        cells: [
          cell("c", { flags: FLAG.INVERSE | FLAG.FAINT }),
          cell("字", { flags: FLAG.WIDE | FLAG.INVISIBLE }),
          cell("", { flags: FLAG.SPACER }),
        ],
      },
    ],
    { ...cursor, x: 2, y: 0 }
  );
  const scrolled = frame([], undefined, false, {
    total: 10,
    offset: 1,
    len: 2,
  });
  const steps: [Frame, PackedFrame][] = [
    [
      first,
      {
        ...first,
        lines: [
          {
            y: 0,
            selection: [0, 2],
            cells: {
              data: new Int32Array([
                0x6f_22,
                -1,
                -1,
                FLAG.WIDE | FLAG.BOLD,
                0,
                -1,
                -1,
                FLAG.SPACER,
                -1,
                0xff_00_00,
                -1,
                FLAG.ITALIC | (2 << 16),
              ]),
              graphemes: ["e\u0301"],
            },
          },
          {
            y: 1,
            cells: {
              data: new Int32Array([
                98,
                -1,
                0x00_00_ff,
                FLAG.BOLD,
                0,
                -1,
                -1,
                0,
                0,
                -1,
                -1,
                0,
              ]),
              graphemes: [],
            },
          },
        ],
      },
    ],
    [
      next,
      {
        ...next,
        lines: [
          {
            y: 1,
            cells: {
              data: new Int32Array([
                99,
                -1,
                -1,
                FLAG.INVERSE | FLAG.FAINT,
                0x5b_57,
                -1,
                -1,
                FLAG.WIDE | FLAG.INVISIBLE,
                0,
                -1,
                -1,
                FLAG.SPACER,
              ]),
              graphemes: [],
            },
          },
        ],
      },
    ],
    [scrolled, { ...scrolled, lines: [] }],
  ];
  for (const [objects, packed] of steps) {
    normal.ops = [];
    compact.ops = [];
    objectRenderer.draw(objects);
    const transferred = structuredClone(packed, {
      transfer: packed.lines.map((row) => row.cells.data.buffer),
    });
    packedRenderer.draw(transferred);
    expect(compact.ops).toEqual(normal.ops);
  }

  const move = (
    x: number,
    style: NonNullable<Frame["cursor"]>["style"],
    y = 0
  ) => {
    const step = frame([], { ...cursor, x, y, style });
    normal.ops = [];
    compact.ops = [];
    objectRenderer.draw(step);
    packedRenderer.draw(step);
    expect(compact.ops).toEqual(normal.ops);
    return normal.ops;
  };
  expect(move(0, "underline").at(-1)).toEqual(["rect", "#0f0", 0, 18, 20, 2]);
  expect(move(1, "bar").at(-1)).toEqual(["rect", "#0f0", 0, 0, 2, 20]);
  expect(move(1, "block_hollow").slice(-4)).toEqual([
    ["rect", "#0f0", 0, 0, 20, 1],
    ["rect", "#0f0", 0, 19, 20, 1],
    ["rect", "#0f0", 0, 0, 1, 20],
    ["rect", "#0f0", 19, 0, 1, 20],
  ]);
  expect(move(1, "block").slice(-2)).toEqual([
    ["rect", "#0f0", 0, 0, 20, 20],
    ["text", "b", "漢", 0, 15],
  ]);
  expect(move(2, "block").slice(-2)).toEqual([
    ["rect", "#0f0", 20, 0, 10, 20],
    ["text", "i", "e\u0301", 20, 15],
  ]);
  expect(move(2, "block", 1).at(-1)).toEqual(["rect", "#0f0", 10, 20, 20, 20]);
});

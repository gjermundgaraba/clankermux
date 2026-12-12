import { EngineError } from "./terminal.ts";
import type { BitField, Engine, Scrollbar, Terminal } from "./terminal.ts";

export const FLAG = {
  BOLD: 1,
  ITALIC: 2,
  FAINT: 4,
  BLINK: 8,
  INVERSE: 16,
  INVISIBLE: 32,
  STRIKETHROUGH: 64,
  OVERLINE: 128,
  WIDE: 256,
  SPACER: 512,
} as const;

export const NO_COLOR = -1;

export interface Cell {
  /** The grapheme, empty for a blank cell. */
  text: string;
  /** 0xRRGGBB or NO_COLOR. */
  fg: number;
  bg: number;
  flags: number;
  /** `GhosttySgrUnderline`: 0 none, 1 single, 2 double, 3 curly, 4 dotted, 5 dashed. */
  underline: number;
}

const CURSOR_STYLES = ["bar", "block", "underline", "block_hollow"] as const;
const STYLE_FLAGS = [
  "bold",
  "italic",
  "faint",
  "blink",
  "inverse",
  "invisible",
  "strikethrough",
  "overline",
] as const;
type CursorStyle = (typeof CURSOR_STYLES)[number];

export interface FrameRow<Cells = Cell[]> {
  y: number;
  cells: Cells;
  /** The selected cells of the row, first and last inclusive. */
  selection?: [number, number];
}

export interface Frame<Cells = Cell[]> {
  cols: number;
  rows: number;
  /** Every row is included and the renderer should clear first. */
  full: boolean;
  background: number;
  foreground: number;
  cursor:
    | {
        x: number;
        y: number;
        visible: boolean;
        blinking: boolean;
        style: CursorStyle;
        color: number;
      }
    | undefined;
  /** The rows that changed, or every row when `full`. */
  lines: FrameRow<Cells>[];
  /** Where the viewport is in the history: scrolled back when it ends
   * above the last row (`offset + len < total`). */
  scrollbar: Scrollbar;
}

export const PACKED_STRIDE = 4;
export const PACKED_TEXT = 0;
export const PACKED_FG = 1;
export const PACKED_BG = 2;
export const PACKED_STYLE = 3;
export const PACKED_FLAGS_MASK = 0xff_ff;
export const PACKED_UNDERLINE_SHIFT = 16;
export interface PackedCells {
  data: Int32Array<ArrayBuffer>;
  /** Only multi-codepoint cells need strings; these are cloned on transfer. */
  graphemes: string[];
}
export type PackedFrame = Frame<PackedCells>;

function scratchLayout(
  e: Engine,
  types: string[]
): { offsets: number[]; size: number } {
  const offsets: number[] = [];
  let size = 0;
  for (const name of types) {
    const align = e.alignOf(name);
    size = Math.ceil(size / align) * align;
    offsets.push(size);
    size += e.sizeOf(name);
  }
  return { offsets, size };
}

export function packedText(cells: PackedCells, x: number): string {
  const code = cells.data[x * PACKED_STRIDE + PACKED_TEXT]!;
  return code < 0
    ? cells.graphemes[-code - 1]!
    : code === 0
      ? ""
      : String.fromCodePoint(code);
}

export class RenderState {
  private readonly state: number;
  private readonly iterator: number;
  private readonly cells: number;
  private readonly keys: {
    data: Record<string, number>;
    row: Record<string, number>;
    cell: Record<string, number>;
  };
  private readonly tags: { codepoint: number; grapheme: number };
  private readonly wide: { wide: number; tail: number };
  private readonly cell: {
    tag: BitField;
    codepoint: BitField;
    wide: BitField;
    styleId: BitField;
  };
  private readonly style: Record<
    (typeof STYLE_FLAGS)[number] | "underline",
    BitField
  >;
  private readonly cursorStyles: Map<number, CursorStyle>;

  readonly engine: Engine;
  constructor(engine: Engine) {
    this.engine = engine;

    this.state = engine.construct("ghostty_render_state_new");
    this.iterator = engine.construct("ghostty_render_state_row_iterator_new");
    this.cells = engine.construct("ghostty_render_state_row_cells_new");
    const values = (name: string, members: string[]) =>
      Object.fromEntries(members.map((m) => [m, engine.enumValue(name, m)]));
    this.keys = {
      data: values("GhosttyRenderStateData", [
        "COLS",
        "ROWS",
        "DIRTY",
        "ROW_ITERATOR",
        "COLORS",
        "CURSOR",
      ]),
      row: values("GhosttyRenderStateRowData", ["CELLS", "SELECTION"]),
      cell: values("GhosttyRenderStateRowCellsData", [
        "RAW",
        "STYLE",
        "BG_COLOR",
        "FG_COLOR",
        "GRAPHEMES_UTF8",
      ]),
    };
    this.tags = {
      codepoint: engine.enumValue("GhosttyCellContentTag", "CODEPOINT"),
      grapheme: engine.enumValue("GhosttyCellContentTag", "CODEPOINT_GRAPHEME"),
    };
    this.wide = {
      wide: engine.enumValue("GhosttyCellWide", "WIDE"),
      tail: engine.enumValue("GhosttyCellWide", "SPACER_TAIL"),
    };
    this.cell = {
      tag: engine.bits("GhosttyCell", "content_tag"),
      codepoint: engine.bits(
        "GhosttyCell",
        "content",
        "CODEPOINT",
        "codepoint"
      ),
      wide: engine.bits("GhosttyCell", "wide"),
      styleId: engine.bits("GhosttyCell", "style_id"),
    };
    this.style = Object.fromEntries(
      [...STYLE_FLAGS, "underline" as const].map((key) => [
        key,
        engine.bits("GhosttyStyleFlags", key),
      ])
    ) as typeof this.style;
    this.cursorStyles = new Map(
      CURSOR_STYLES.map((style) => [
        engine.enumValue("GhosttyCursorStyle", style.toUpperCase()),
        style,
      ])
    );
  }

  update(term: Terminal): Frame {
    return this.frame(term, (cols) => {
      const cells: Cell[] = [];
      this.readRow(cols, (codepoint, text, fg, bg, flags, underline) => {
        cells.push({
          text: codepoint ? String.fromCodePoint(codepoint) : text,
          fg,
          bg,
          flags,
          underline,
        });
      });
      return cells;
    });
  }

  updatePacked(term: Terminal): PackedFrame {
    return this.frame(term, (cols) => {
      const data = new Int32Array(cols * PACKED_STRIDE);
      const graphemes: string[] = [];
      let at = 0;
      this.readRow(cols, (codepoint, text, fg, bg, flags, underline) => {
        data[at + PACKED_TEXT] =
          text === "" ? codepoint : -graphemes.push(text);
        data[at + PACKED_FG] = fg;
        data[at + PACKED_BG] = bg;
        data[at + PACKED_STYLE] = flags | (underline << PACKED_UNDERLINE_SHIFT);
        at += PACKED_STRIDE;
      });
      return { data: data.subarray(0, at), graphemes };
    });
  }

  takePackedFrame(term: Terminal): PackedFrame {
    const frame = this.updatePacked(term);
    this.clean();
    return frame;
  }

  private frame<Cells>(
    term: Terminal,
    readRow: (cols: number) => Cells
  ): Frame<Cells> {
    const e = this.engine;
    e.check("ghostty_render_state_update", this.state, term.handle);
    // Read with the update: the render state does not keep the scroll position.
    const { scrollbar } = term;
    const u16 = (key: number) =>
      e.scratch(4, (out) => {
        e.check("ghostty_render_state_get", this.state, key, out);
        return e.view.getUint16(out, true);
      });
    const cols = u16(this.keys.data.COLS!);
    const rows = u16(this.keys.data.ROWS!);
    const dirty = e.scratch(4, (out) => {
      e.check(
        "ghostty_render_state_get",
        this.state,
        this.keys.data.DIRTY!,
        out
      );
      return e.view.getInt32(out, true);
    });
    const full = dirty === e.enumValue("GhosttyRenderStateDirty", "FULL");

    const { background, foreground, cursorColor } = e.withBytes(
      e.pack("GhosttyRenderStateColors", {}),
      (colors) => {
        e.check(
          "ghostty_render_state_get",
          this.state,
          this.keys.data.COLORS!,
          colors
        );
        const rgb = (key: string) =>
          e.readRgb(colors + e.offsetOf("GhosttyRenderStateColors", key));
        return {
          background: rgb("background"),
          foreground: rgb("foreground"),
          cursorColor: e.field(
            "GhosttyRenderStateColors",
            colors,
            "cursor_has_value"
          )
            ? rgb("cursor")
            : NO_COLOR,
        };
      }
    );

    const cursor = e.withBytes(
      e.pack("GhosttyRenderStateCursor", {}),
      (ptr): Frame["cursor"] => {
        e.check(
          "ghostty_render_state_get",
          this.state,
          this.keys.data.CURSOR!,
          ptr
        );
        const f = (key: string) =>
          e.field("GhosttyRenderStateCursor", ptr, key);
        return f("viewport_has_value")
          ? {
              x: f("viewport_x"),
              y: f("viewport_y"),
              visible: f("visible") !== 0,
              blinking: f("blinking") !== 0,
              style: this.cursorStyles.get(f("visual_style")) ?? "block",
              color: cursorColor,
            }
          : undefined;
      }
    );

    const lines: FrameRow<Cells>[] = [];
    // Iterator and cells containers are passed by address of their handle.
    e.scratch(8, (out) => {
      e.view.setUint32(out, this.iterator, true);
      e.check(
        "ghostty_render_state_get",
        this.state,
        this.keys.data.ROW_ITERATOR!,
        out
      );
      while (
        e.call(
          "ghostty_render_state_row_iterator_next_dirty",
          this.iterator,
          out + 4
        )
      ) {
        const y = e.view.getUint16(out + 4, true);
        const row: FrameRow<Cells> = { y, cells: readRow(cols) };
        const selection = this.rowSelection();
        if (selection) {
          row.selection = selection;
        }
        lines.push(row);
      }
    });
    return {
      cols,
      rows,
      full,
      background,
      foreground,
      cursor,
      lines,
      scrollbar,
    };
  }

  private rowSelection(): [number, number] | undefined {
    const e = this.engine;
    const size = e.sizeOf("GhosttyRenderStateRowSelection");
    return e.scratch(size, (out) => {
      e.view.setUint32(out, size, true);
      if (
        !e.present(
          "ghostty_render_state_row_get",
          this.iterator,
          this.keys.row.SELECTION!,
          out
        )
      ) {
        return undefined;
      }
      const field = (key: string) =>
        e.field("GhosttyRenderStateRowSelection", out, key);
      return [field("start_x"), field("end_x")];
    });
  }

  private readRow(
    cols: number,
    write: (
      codepoint: number,
      text: string,
      fg: number,
      bg: number,
      flags: number,
      underline: number
    ) => void
  ): void {
    const e = this.engine;
    e.scratch(4, (out) => {
      e.view.setUint32(out, this.cells, true);
      e.check(
        "ghostty_render_state_row_get",
        this.iterator,
        this.keys.row.CELLS!,
        out
      );
    });
    let count = 0;
    const utf8Cap = 64;
    const layout = scratchLayout(e, [
      "GhosttyCell",
      "GhosttyColorRgb",
      "GhosttyStyle",
      "GhosttyBuffer",
    ]);
    e.scratch(layout.size + utf8Cap, (scratch) => {
      const [raw, color, style, buffer] = layout.offsets.map(
        (offset) => scratch + offset
      ) as [number, number, number, number];
      const utf8 = scratch + layout.size;
      let previousStyle = -1;
      let fg = NO_COLOR;
      let bg = NO_COLOR;
      let styleFlags = 0;
      let underline = 0;
      while (
        e.call("ghostty_render_state_row_cells_next", this.cells) &&
        count < cols
      ) {
        e.check(
          "ghostty_render_state_row_cells_get",
          this.cells,
          this.keys.cell.RAW!,
          raw
        );
        const tag = e.readBits(raw, this.cell.tag);
        const wide = e.readBits(raw, this.cell.wide);
        let codepoint = 0;
        let text = "";
        if (tag === this.tags.codepoint) {
          codepoint = e.readBits(raw, this.cell.codepoint);
        } else if (tag === this.tags.grapheme) {
          text = this.graphemes(buffer, utf8, utf8Cap);
        }
        const styleId = e.readBits(raw, this.cell.styleId);
        const textCell =
          tag === this.tags.codepoint || tag === this.tags.grapheme;
        if (!textCell || styleId !== previousStyle) {
          previousStyle = textCell ? styleId : -1;
          fg = this.color(this.keys.cell.FG_COLOR!, color);
          bg = this.color(this.keys.cell.BG_COLOR!, color);
          styleFlags = 0;
          underline = 0;
          if (styleId !== 0) {
            e.check(
              "ghostty_render_state_row_cells_get",
              this.cells,
              this.keys.cell.STYLE!,
              style
            );
            const at = style + e.offsetOf("GhosttyStyle", "flags");
            for (const key of STYLE_FLAGS) {
              if (e.readBits(at, this.style[key])) {
                styleFlags |= FLAG[key.toUpperCase() as Uppercase<typeof key>];
              }
            }
            underline = e.readBits(at, this.style.underline);
          }
        }
        let flags = styleFlags;
        if (wide === this.wide.wide) {
          flags |= FLAG.WIDE;
        }
        if (wide === this.wide.tail) {
          flags |= FLAG.SPACER;
        }
        write(codepoint, text, fg, bg, flags, underline);
        count++;
      }
    });
  }

  private color(key: number, out: number): number {
    const e = this.engine;
    const code = e.call(
      "ghostty_render_state_row_cells_get",
      this.cells,
      key,
      out
    );
    if (code === e.result.NO_VALUE) {
      return NO_COLOR;
    }
    if (code !== e.result.SUCCESS) {
      throw new EngineError("ghostty_render_state_row_cells_get", code);
    }
    return e.readRgb(out);
  }

  private graphemes(buffer: number, utf8: number, cap: number): string {
    const e = this.engine;
    e.view.setUint32(buffer + e.offsetOf("GhosttyBuffer", "ptr"), utf8, true);
    e.view.setUint32(buffer + e.offsetOf("GhosttyBuffer", "cap"), cap, true);
    e.view.setUint32(buffer + e.offsetOf("GhosttyBuffer", "len"), 0, true);
    const code = e.call(
      "ghostty_render_state_row_cells_get",
      this.cells,
      this.keys.cell.GRAPHEMES_UTF8!,
      buffer
    );
    if (code === e.result.SUCCESS) {
      const len = e.field("GhosttyBuffer", buffer, "len");
      return new TextDecoder().decode(e.memory.slice(utf8, utf8 + len));
    }
    if (code !== e.result.OUT_OF_SPACE) {
      throw new EngineError("ghostty_render_state_row_cells_get", code);
    }
    const needed = e.field("GhosttyBuffer", buffer, "len");
    return new TextDecoder().decode(
      e.growing(
        "ghostty_render_state_row_cells_get",
        needed,
        (big, bigCap, len) => {
          e.view.setUint32(
            buffer + e.offsetOf("GhosttyBuffer", "ptr"),
            big,
            true
          );
          e.view.setUint32(
            buffer + e.offsetOf("GhosttyBuffer", "cap"),
            bigCap,
            true
          );
          const again = e.call(
            "ghostty_render_state_row_cells_get",
            this.cells,
            this.keys.cell.GRAPHEMES_UTF8!,
            buffer
          );
          e.view.setUint32(len, e.field("GhosttyBuffer", buffer, "len"), true);
          return again;
        }
      )
    );
  }

  clean(): void {
    this.engine.check("ghostty_render_state_clean", this.state);
  }

  free(): void {
    this.engine.call("ghostty_render_state_row_cells_free", this.cells);
    this.engine.call("ghostty_render_state_row_iterator_free", this.iterator);
    this.engine.call("ghostty_render_state_free", this.state);
  }
}

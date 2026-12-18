import type { Engine, Terminal } from "./terminal.ts";

export type MouseTracking = "none" | "click" | "drag" | "any";
export type MouseAction = "press" | "release" | "motion";
export type MouseButton =
  | "left"
  | "middle"
  | "right"
  | "four"
  | "five"
  | "six"
  | "seven"
  | "eight"
  | "nine";

export interface MouseInput {
  action: MouseAction;
  button?: MouseButton;
  x: number;
  y: number;
  shift: boolean;
  ctrl: boolean;
  alt: boolean;
  anyButtonPressed: boolean;
}

export interface MouseCellSize {
  width: number;
  height: number;
}

const MODS = { SHIFT: 1, CTRL: 1 << 1, ALT: 1 << 2 };

export class MouseEncoder {
  private readonly encoder: number = 0;
  private readonly probe: number = 0;
  private readonly event: number = 0;
  private readonly actions: Record<MouseAction, number>;
  private readonly buttons: Record<MouseButton, number>;
  private readonly options: {
    size: number;
    anyButtonPressed: number;
    trackLastCell: number;
  };

  readonly engine: Engine;
  constructor(engine: Engine) {
    this.engine = engine;

    this.actions = {
      press: engine.enumValue("GhosttyMouseAction", "PRESS"),
      release: engine.enumValue("GhosttyMouseAction", "RELEASE"),
      motion: engine.enumValue("GhosttyMouseAction", "MOTION"),
    };
    this.buttons = {
      left: engine.enumValue("GhosttyMouseButton", "LEFT"),
      middle: engine.enumValue("GhosttyMouseButton", "MIDDLE"),
      right: engine.enumValue("GhosttyMouseButton", "RIGHT"),
      four: engine.enumValue("GhosttyMouseButton", "FOUR"),
      five: engine.enumValue("GhosttyMouseButton", "FIVE"),
      six: engine.enumValue("GhosttyMouseButton", "SIX"),
      seven: engine.enumValue("GhosttyMouseButton", "SEVEN"),
      eight: engine.enumValue("GhosttyMouseButton", "EIGHT"),
      nine: engine.enumValue("GhosttyMouseButton", "NINE"),
    };
    this.options = {
      size: engine.enumValue("GhosttyMouseEncoderOption", "SIZE"),
      anyButtonPressed: engine.enumValue(
        "GhosttyMouseEncoderOption",
        "ANY_BUTTON_PRESSED"
      ),
      trackLastCell: engine.enumValue(
        "GhosttyMouseEncoderOption",
        "TRACK_LAST_CELL"
      ),
    };

    try {
      this.encoder = engine.construct("ghostty_mouse_encoder_new");
      this.probe = engine.construct("ghostty_mouse_encoder_new");
      this.event = engine.construct("ghostty_mouse_event_new");
      engine.withBytes(new Uint8Array([1]), (ptr) => {
        engine.check(
          "ghostty_mouse_encoder_set",
          this.encoder,
          this.options.trackLastCell,
          ptr
        );
      });
    } catch (error) {
      this.#release();
      throw error;
    }
  }

  tracking(term: Terminal): MouseTracking {
    if (!term.mouseTracking) {
      return "none";
    }
    this.engine.check(
      "ghostty_mouse_encoder_set_from_terminal",
      this.probe,
      term.handle
    );
    if (!this.wouldEncode("press", "left")) {
      return "none";
    }
    if (this.wouldEncode("motion", undefined)) {
      return "any";
    }
    if (this.wouldEncode("motion", "left")) {
      return "drag";
    }
    return "click";
  }

  encode(term: Terminal, input: MouseInput, cell: MouseCellSize): Uint8Array {
    const e = this.engine;
    const cellWidth = Math.max(1, Math.round(cell.width));
    const cellHeight = Math.max(1, Math.round(cell.height));
    e.check(
      "ghostty_mouse_encoder_set_from_terminal",
      this.encoder,
      term.handle
    );
    const size = e.pack("GhosttyMouseEncoderSize", {
      screen_width: term.cols * cellWidth,
      screen_height: term.rows * cellHeight,
      cell_width: cellWidth,
      cell_height: cellHeight,
    });
    e.withBytes(size, (ptr) => {
      e.check(
        "ghostty_mouse_encoder_set",
        this.encoder,
        this.options.size,
        ptr
      );
    });
    e.withBytes(new Uint8Array([input.anyButtonPressed ? 1 : 0]), (ptr) => {
      e.check(
        "ghostty_mouse_encoder_set",
        this.encoder,
        this.options.anyButtonPressed,
        ptr
      );
    });
    this.fillEvent(
      input.action,
      input.button,
      (input.shift ? MODS.SHIFT : 0) |
        (input.ctrl ? MODS.CTRL : 0) |
        (input.alt ? MODS.ALT : 0),
      input.x * cellWidth,
      input.y * cellHeight
    );
    return e.growing("ghostty_mouse_encoder_encode", 32, (buf, cap, len) =>
      e.call(
        "ghostty_mouse_encoder_encode",
        this.encoder,
        this.event,
        buf,
        cap,
        len
      )
    );
  }

  reset(): void {
    this.engine.check("ghostty_mouse_encoder_reset", this.encoder);
  }

  free(): void {
    this.#release();
  }

  #release(): void {
    this.engine.call("ghostty_mouse_event_free", this.event);
    this.engine.call("ghostty_mouse_encoder_free", this.probe);
    this.engine.call("ghostty_mouse_encoder_free", this.encoder);
  }

  private fillEvent(
    action: MouseAction,
    button: MouseButton | undefined,
    mods: number,
    x: number,
    y: number
  ): void {
    const e = this.engine;
    e.check("ghostty_mouse_event_set_action", this.event, this.actions[action]);
    if (button === undefined) {
      e.check("ghostty_mouse_event_clear_button", this.event);
    } else {
      e.check(
        "ghostty_mouse_event_set_button",
        this.event,
        this.buttons[button]
      );
    }
    e.check("ghostty_mouse_event_set_mods", this.event, mods);
    const position = e.pack("GhosttyMousePosition", { x, y });
    // The position is passed by value, which the wasm ABI passes by address.
    e.withBytes(position, (ptr) => {
      e.check("ghostty_mouse_event_set_position", this.event, ptr);
    });
  }

  private wouldEncode(
    action: MouseAction,
    button: MouseButton | undefined
  ): boolean {
    const e = this.engine;
    this.fillEvent(action, button, 0, 0, 0);
    return e.scratch(4, (len) => {
      const code = e.call(
        "ghostty_mouse_encoder_encode",
        this.probe,
        this.event,
        0,
        0,
        len
      );
      return code === e.result.OUT_OF_SPACE && e.view.getUint32(len, true) > 0;
    });
  }
}

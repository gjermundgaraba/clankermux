import { ClientError, connect } from "@gjermundgaraba/clankermux";
import type {
  Client,
  Copy,
  Event,
  EventGap,
  Link,
  Terminal,
  Until,
  Waited,
} from "@gjermundgaraba/clankermux";
import type { ToPage } from "@gjermundgaraba/clankermux/worker";

import { render } from "./render.ts";

interface Mounted {
  terminal: Terminal;
  canvas: HTMLCanvasElement;
  links: Link[];
  statuses: string[];
  copies: Copy[];
}

let client: Client | undefined;
const mounted = new Map<string, Mounted>();
const events: (Event | EventGap)[] = [];
const clientLinks: Link[] = [];
const frames: Extract<ToPage, { type: "frame" }>[] = [];
const mouseModes = new Map<
  number,
  Extract<ToPage, { type: "mouse" }>["tracking"]
>();
const paints = new Map<number, FrameRequestCallback>();
let nextPaint = 0;

async function afterServerRoundTrip(): Promise<void> {
  await client!.list();
}

const harness = {
  render,
  async connect(url: string): Promise<void> {
    const worker = new Worker("./worker.js", { type: "module" });
    worker.addEventListener("message", ({ data }: MessageEvent<ToPage>) => {
      if (data.type === "frame") {
        frames.push(data);
      } else if (data.type === "mouse") {
        mouseModes.set(data.mount, data.tracking);
      }
    });
    client = await connect({ url, worker, wasm: "./ghostty-vt.wasm" });
    client.onEvent((event) => {
      events.push(event);
    });
    client.onLink((link) => {
      clientLinks.push(link);
    });
  },

  mount(
    name: string,
    session: string,
    options: { ackOnFocus?: boolean } = {}
  ): Terminal {
    const container = document.createElement("div");
    container.className = "terminal";
    const canvas = document.createElement("canvas");
    canvas.id = name;
    canvas.tabIndex = 0;
    container.append(canvas);
    document.body.append(container);
    const terminal = client!.mount({
      canvas,
      container,
      session,
      font: "14px monospace",
      colors: () => ({ fg: "#24292e", bg: "#ffffff", cursor: "#24292e" }),
      ...options,
    });
    const entry: Mounted = {
      terminal,
      canvas,
      links: [],
      statuses: [],
      copies: [],
    };
    terminal.onLink((link) => {
      entry.links.push(link);
    });
    terminal.onCopy((copy) => {
      entry.copies.push(copy);
    });
    terminal.onStatus((text) => {
      entry.statuses.push(text);
    });
    mounted.set(name, entry);
    return terminal;
  },

  frames: () => frames,
  mouse: (): Extract<ToPage, { type: "mouse" }>["tracking"] =>
    [...mouseModes.values()].at(-1) ?? "none",
  pendingPaints: () => paints.size,
  holdPaints(): void {
    window.requestAnimationFrame = (callback) => {
      paints.set(++nextPaint, callback);
      return nextPaint;
    };
    window.cancelAnimationFrame = (id) => {
      paints.delete(id);
    };
  },
  paint(): void {
    const ready = [...paints.values()];
    paints.clear();
    for (const paint of ready) {
      paint(performance.now());
    }
  },

  link: (name: string): Link | undefined => mounted.get(name)?.links.at(-1),
  clientLinks: (): Link[] => clientLinks,
  latest(name: string): {
    link: Link | undefined;
    scroll: number | undefined;
    status: string | undefined;
  } {
    const { terminal } = mounted.get(name)!;
    const seen: { link?: Link; scroll?: number; status?: string } = {};
    terminal.onLink((link) => {
      seen.link = link;
    })();
    terminal.onScroll((rows) => {
      seen.scroll = rows;
    })();
    terminal.onStatus((text) => {
      seen.status = text;
    })();
    return { link: seen.link, scroll: seen.scroll, status: seen.status };
  },
  async closedWhileWaiting(
    session: string
  ): Promise<{ kind: string } | undefined> {
    const waiting = client!.wait(session, {
      output: { text: "never-printed" },
    });
    await afterServerRoundTrip();
    client!.close();
    try {
      await waiting;
      return undefined;
    } catch (error) {
      return { kind: (error as ClientError).kind };
    }
  },
  statuses: (name: string): string[] => mounted.get(name)?.statuses ?? [],
  copies: (name: string): Copy[] => mounted.get(name)?.copies ?? [],
  events: (): (Event | EventGap)[] => events,

  async wait(
    session: string,
    until: Until,
    abortMs?: number
  ): Promise<
    | { waited: Waited }
    | { error: { name: string; kind: string; code: string | undefined } }
  > {
    const abort = new AbortController();
    if (abortMs === 0) {
      abort.abort();
    } else if (abortMs !== undefined) {
      setTimeout(() => {
        abort.abort();
      }, abortMs);
    }
    try {
      return {
        waited: await client!.wait(session, until, { signal: abort.signal }),
      };
    } catch (error) {
      if (!(error instanceof ClientError)) {
        throw error;
      }
      return {
        error: { name: error.name, kind: error.kind, code: error.code },
      };
    }
  },

  waiting: undefined as Promise<Waited> | undefined,
  async startWait(session: string, until: Until): Promise<void> {
    harness.waiting = client!.wait(session, until);
    await afterServerRoundTrip();
  },
  waited: (): Promise<Waited> => harness.waiting!,
};

export type Harness = typeof harness;

declare global {
  var harness: () => Harness;
}

globalThis.harness = () => harness;

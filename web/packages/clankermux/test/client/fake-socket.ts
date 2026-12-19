import { expect, vi } from "vitest";

import { FrameType, encodeFrame, parseFrame } from "../../src/proto/index.ts";
import type { Frame, Session } from "../../src/proto/index.ts";
import { welcome } from "./bodies.ts";

export class FakeSocket {
  static all: FakeSocket[] = [];
  static onCreate: ((socket: FakeSocket) => boolean) | undefined;
  binaryType = "";
  onopen: (() => void) | null = null;
  onmessage: ((e: { data: ArrayBuffer }) => void) | null = null;
  onerror: (() => void) | null = null;
  onclose: ((e?: { code: number; reason: string }) => void) | null = null;
  sent: Frame[] = [];
  closed = false;

  readonly url: string;
  constructor(url: string) {
    this.url = url;

    FakeSocket.all.push(this);
    if (!FakeSocket.onCreate || FakeSocket.onCreate(this)) {
      queueMicrotask(() => {
        if (!this.closed) {
          this.onopen?.();
        }
      });
    }
  }

  send(bytes: Uint8Array): void {
    this.sent.push(parseFrame(bytes, 1 << 20));
  }

  close(code?: number, reason = ""): void {
    if (this.closed) {
      return;
    }
    this.closed = true;
    this.onclose?.(code === undefined ? undefined : { code, reason });
  }

  push(type: FrameType, channel: number, body: unknown): void {
    const bytes = encodeFrame(
      type,
      channel,
      new TextEncoder().encode(JSON.stringify(body))
    );
    this.pushRaw(bytes);
  }

  pushRaw(bytes: Uint8Array): void {
    this.onmessage?.({ data: new Uint8Array(bytes).buffer });
  }

  bodies(
    type: FrameType
  ): { channel: number; body: Record<string, unknown> }[] {
    return this.sent
      .filter((f) => f.header.type === type)
      .map((f) => ({
        channel: f.header.channel,
        body: JSON.parse(new TextDecoder().decode(f.payload)) as Record<
          string,
          unknown
        >,
      }));
  }

  request(method: string, after = 0) {
    return vi.waitUntil(() =>
      this.bodies(FrameType.Request)
        .map(
          ({ body }) =>
            body as {
              id: number;
              method: string;
              params: Record<string, unknown>;
            }
        )
        .find((request) => request.method === method && request.id > after)
    );
  }

  async welcome(
    incarnation = "i",
    engine?: string,
    capabilities: string[] = []
  ): Promise<void> {
    await vi.waitFor(() => {
      expect(this.bodies(FrameType.Hello)).toHaveLength(1);
    });
    this.push(FrameType.Welcome, 0, {
      ...welcome(incarnation, engine),
      capabilities,
    });
  }

  async serve(
    sessions: Session[] = [],
    {
      incarnation = "i",
      latest = 0,
      gap = false,
      engine,
    }: {
      incarnation?: string;
      latest?: number;
      gap?: boolean;
      engine?: string;
    } = {}
  ): Promise<void> {
    await this.welcome(incarnation, engine);
    const subscribe = await this.request("subscribe");
    const result =
      subscribe.params.after === undefined
        ? { sessions, oldest: 1, latest }
        : { oldest: 1, latest, gap };
    this.push(FrameType.Reply, 0, { id: subscribe.id, result });
    if (subscribe.params.after !== undefined && gap) {
      const list = await this.request("list", subscribe.id);
      this.push(FrameType.Reply, 0, { id: list.id, result: { sessions } });
    }
  }

  async opened(session: string): Promise<number> {
    const open = await vi.waitUntil(() =>
      this.bodies(FrameType.Open).findLast(
        (frame) => frame.body.session === session
      )
    );
    return open.channel;
  }
}

export function stubWebSocket(): void {
  FakeSocket.all = [];
  FakeSocket.onCreate = undefined;
  vi.stubGlobal("WebSocket", FakeSocket);
}

export function socket(index: number): Promise<FakeSocket> {
  return vi.waitUntil(() => FakeSocket.all[index], { timeout: 5000 });
}

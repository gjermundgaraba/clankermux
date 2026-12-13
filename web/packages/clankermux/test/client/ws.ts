import { WebSocket } from "ws";
import type { ClientOptions } from "ws";

import type { SocketClose, Transport } from "../../src/client/connection.ts";

export class WsTransport implements Transport {
  onMessage: ((bytes: Uint8Array) => void) | undefined;
  onClose: ((close?: SocketClose) => void) | undefined;

  private readonly ws: WebSocket;
  constructor(ws: WebSocket) {
    this.ws = ws;

    ws.on("message", (data: Buffer) => this.onMessage?.(data));
    ws.on("close", (code: number, reason: Buffer) =>
      this.onClose?.({ code, reason: reason.toString() })
    );
    ws.on("error", () => {
      ws.terminate();
    });
  }

  static connect(url: string, options: ClientOptions): Promise<WsTransport> {
    return new Promise((resolve, reject) => {
      const ws = new WebSocket(url, options);
      ws.once("open", () => {
        resolve(new WsTransport(ws));
      });
      ws.once("error", reject);
    });
  }

  send(bytes: Uint8Array): void {
    this.ws.send(bytes);
  }

  close(): void {
    this.ws.close();
  }
}

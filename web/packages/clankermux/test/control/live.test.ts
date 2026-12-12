import { connect as netConnect } from "node:net";

import {
  ClientError,
  UnixSocketTransport,
  connectControl,
  connectSocket,
} from "@gjermundgaraba/clankermux/control";
import type { ControlClient, Event } from "@gjermundgaraba/clankermux/control";
import { afterAll, beforeAll, expect, test, vi } from "vitest";

import { serve } from "../client/server.ts";
import type { Served } from "../client/server.ts";

let served: Served;

beforeAll(async () => {
  served = await serve();
});

afterAll(() => served?.stop());

test("connectSocket speaks the full control surface without Worker or WASM", async () => {
  const client = await connectSocket(served.socket, {
    client: { name: "node-control", version: "0.1.0" },
  });
  try {
    expect(client.welcome.version).toBe(2);
    expect(client.welcome.incarnation).toBeTruthy();

    const catalog = await client.describe();
    expect(catalog.methods.some((m) => m.name === "create")).toBe(true);
    const waitDesc = await client.describe("wait");
    expect(waitDesc.method.name).toBe("wait");

    const session = await client.create({
      argv: ["/bin/cat"],
      cols: 40,
      rows: 10,
      on_exit: "keep",
    });
    expect(session.status).toBe("running");

    const listed = await client.sessions();
    expect(listed.some((s) => s.id === session.id)).toBe(true);

    const labeled = await client.label(session.id, "control-test");
    expect(labeled.label).toBe("control-test");

    await client.resize(session.id, { cols: 50, rows: 12, policy: "fixed" });
    const inspected = await client.inspect(session.id);
    expect(inspected.cols).toBe(50);
    expect(inspected.rows).toBe(12);
    expect(inspected.size.policy).toBe("fixed");

    const sent = await client.send(session.id, {
      text: "hello-control\n",
      wait: { until: { output: { text: "hello-control" } }, timeout_ms: 5000 },
    });
    expect(sent.wait?.reason).toBe("matched");
    expect(sent.wait?.match?.text).toBe("hello-control");

    const screen = await client.read(session.id);
    expect(screen.text).toContain("hello-control");

    const tailed = await client.tail(session.id, 0);
    expect(tailed.text).toContain("hello-control");

    const timedOut = await client.wait(
      session.id,
      { output: { text: "never-arrives" } },
      { timeout_ms: 50 }
    );
    expect(timedOut.reason).toBe("timeout");

    await expect(client.detach(session.id, 999_999)).rejects.toMatchObject({
      kind: "server",
      code: "no_such_attachment",
    });

    await client.signal(session.id, "KILL");
    const exited = await client.wait(
      session.id,
      { exited: true },
      { timeout_ms: 5000 }
    );
    expect(exited.reason).toBe("exited");
    expect(exited.exit).toEqual({ signal: "KILL" });

    await client.remove(session.id);
    await expect(client.inspect(session.id)).rejects.toMatchObject({
      kind: "server",
      code: "no_such_session",
    });
  } finally {
    client.close();
  }
});

test("subscribe delivers live events and replays missed events with after and incarnation", async () => {
  const subscriber = await connectSocket(served.socket);
  const driver = await connectSocket(served.socket);
  let replayer: ControlClient | undefined;
  try {
    const events: Event[] = [];
    subscriber.onEvent((event) => {
      events.push(event);
    });
    const sub = await subscriber.subscribe();
    const cursor = sub.latest;

    const session = await driver.create({
      argv: [
        "/bin/sh",
        "-c",
        "printf '\\033]7501;state=done:id=d\\033\\\\\\007'; exec cat",
      ],
      on_exit: "keep",
    });
    await vi.waitFor(() => {
      expect(
        events.some(
          (e) => e.event === "session_created" && e.session.id === session.id
        )
      ).toBe(true);
      expect(
        events.some((e) => e.event === "bell" && e.id === session.id)
      ).toBe(true);
      expect(
        events.some(
          (e) => e.event === "program_status_changed" && e.id === session.id
        )
      ).toBe(true);
    });

    const acked = await driver.ack(session.id, ["d"]);
    expect(acked.record_ids).toEqual(["d"]);

    await driver.end(session.id);
    await driver.wait(session.id, { exited: true }, { timeout_ms: 5000 });
    await driver.remove(session.id);
    await vi.waitFor(() => {
      expect(
        events.some(
          (e) => e.event === "session_exited" && e.session.id === session.id
        )
      ).toBe(true);
      expect(
        events.some((e) => e.event === "session_removed" && e.id === session.id)
      ).toBe(true);
    });

    replayer = await connectSocket(served.socket);
    const replayed: Event[] = [];
    replayer.onEvent((event) => {
      replayed.push(event);
    });
    const replaySub = await replayer.subscribe({
      after: cursor,
      incarnation: subscriber.welcome.incarnation,
    });
    expect(replaySub.gap).toBeFalsy();
    await vi.waitFor(() => {
      expect(
        replayed.some(
          (e) => e.event === "session_created" && e.session.id === session.id
        )
      ).toBe(true);
      expect(
        replayed.some(
          (e) => e.event === "session_removed" && e.id === session.id
        )
      ).toBe(true);
    });
  } finally {
    subscriber.close();
    driver.close();
    replayer?.close();
  }
});

test("AbortSignal cancels in-flight wait and send-with-wait on the live server", async () => {
  const client = await connectSocket(served.socket);
  let sessionId: string | undefined;
  try {
    const session = await client.create({
      argv: ["/bin/cat"],
      on_exit: "remove",
    });
    sessionId = session.id;

    const controller = new AbortController();
    const pendingWait = client.wait(
      session.id,
      { output: { text: "never-printed" } },
      { signal: controller.signal }
    );
    setTimeout(() => {
      controller.abort();
    }, 50);
    await expect(pendingWait).rejects.toSatisfy(
      (err: unknown) =>
        err instanceof ClientError &&
        err.kind === "server" &&
        err.code === "cancelled"
    );

    const early = new AbortController();
    early.abort();
    await expect(
      client.wait(
        session.id,
        { output: { text: "never-printed" } },
        { signal: early.signal }
      )
    ).rejects.toMatchObject({ kind: "server", code: "cancelled" });

    const sendController = new AbortController();
    const pendingSend = client.send(
      session.id,
      { text: "hi\n", wait: { until: { output: { text: "never-printed" } } } },
      { signal: sendController.signal }
    );
    setTimeout(() => {
      sendController.abort();
    }, 50);
    await expect(pendingSend).rejects.toMatchObject({
      kind: "server",
      code: "cancelled",
    });
  } finally {
    if (sessionId) {
      await client.signal(sessionId, "KILL").catch(() => undefined);
    }
    client.close();
  }
});

test("UnixSocketTransport works with an existing net.Socket and close rejects pending waits", async () => {
  const raw = await new Promise<ReturnType<typeof netConnect>>(
    (resolve, reject) => {
      const socket = netConnect(served.socket);
      socket.once("connect", () => {
        resolve(socket);
      });
      socket.once("error", reject);
    }
  );
  const client = await connectControl(new UnixSocketTransport(raw));
  let sessionId: string | undefined;
  try {
    const session = await client.create({
      argv: ["/bin/cat"],
      on_exit: "remove",
    });
    sessionId = session.id;
    const ended = new Promise<ClientError>((resolve) => {
      client.onEnd(resolve);
    });
    const pending = client.wait(session.id, { output: { text: "never" } });
    client.close();
    await expect(pending).rejects.toMatchObject({ kind: "closed" });
    await expect(ended).resolves.toMatchObject({ kind: "closed" });
  } finally {
    if (sessionId) {
      const cleanup = await connectSocket(served.socket);
      await cleanup.signal(sessionId, "KILL").catch(() => undefined);
      cleanup.close();
    }
  }

  await expect(connectSocket(`${served.socket}.missing`)).rejects.toThrow(
    /ENOENT/u
  );
});

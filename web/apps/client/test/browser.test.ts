import { execFile, spawn } from "node:child_process";
import type { ChildProcess } from "node:child_process";
import {
  existsSync,
  mkdtempSync,
  readFileSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import type { Server } from "node:http";
import {
  createServer as createTcpServer,
  connect as tcpConnect,
} from "node:net";
import type { Socket } from "node:net";
import { tmpdir } from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { promisify } from "node:util";

import type { Session } from "@gjermundgaraba/clankermux";
import { chromium } from "playwright-core";
import type { Browser, BrowserContext, Page } from "playwright-core";
import { afterAll, afterEach, beforeAll, expect, test, vi } from "vitest";

import { listeningOn } from "../../../packages/clankermux/test/client/listening.ts";
import { buildPage } from "../scripts/build.ts";
import { pageServer } from "../scripts/serve.ts";

// oxlint-disable-next-line typescript/strict-void-return -- Node promisifies execFile through its custom symbol despite the ChildProcess return.
const run = promisify(execFile);
const here = fileURLToPath(new URL(".", import.meta.url));
const root = `${here}../../../../`;
const measure = process.env.CLANKERMUX_MEASURE === "1";
const binary = `${root}target/${measure ? "release" : "debug"}/clankermux`;
if (!existsSync(binary)) {
  throw new Error(`${binary} is missing: run cargo build first`);
}
const tls = `${root}web/packages/clankermux/test/client/fixtures/tls/`;

vi.setConfig({ testTimeout: 60_000, hookTimeout: 60_000 });

class Proxy {
  private readonly server = createTcpServer((socket) => {
    this.take(socket);
  });
  private readonly open = new Set<Socket>();
  accepted = 0;
  down = false;
  target = 0;
  delay = 0;

  async listen(): Promise<number> {
    await new Promise<void>((resolve) => {
      this.server.listen(0, "127.0.0.1", resolve);
    });
    return (this.server.address() as { port: number }).port;
  }

  private take(socket: Socket): void {
    if (this.down) {
      socket.destroy();
      return;
    }
    this.accepted++;
    const upstream = tcpConnect(this.target, "127.0.0.1");
    for (const [from, to] of [
      [socket, upstream],
      [upstream, socket],
    ] as const) {
      if (this.delay > 0) {
        from.on("data", (chunk: Buffer) => {
          setTimeout(() => {
            if (!to.destroyed) {
              to.write(chunk);
            }
          }, this.delay);
        });
      } else {
        from.pipe(to);
      }
      from.on("error", () => {
        to.destroy();
      });
      from.on("close", () => {
        to.destroy();
      });
      this.open.add(from);
      from.on("close", () => {
        this.open.delete(from);
      });
    }
  }

  cut(): void {
    this.down = true;
    for (const socket of this.open) {
      socket.destroy();
    }
  }

  close(): Promise<void> {
    this.cut();
    return new Promise((resolve) => {
      this.server.close(() => {
        resolve();
      });
    });
  }
}

let dir: string;
let socketPath: string;
let server: ChildProcess | undefined;
let page_: Server;
let origin: string;
const proxy = new Proxy();
let proxyUrl: string;
let browser: Browser;

async function serve(): Promise<void> {
  server = spawn(
    binary,
    [
      "--socket",
      socketPath,
      "serve",
      "--ws",
      "127.0.0.1:0",
      "--origin",
      origin,
      "--tls-cert",
      `${tls}cert.pem`,
      "--tls-key",
      `${tls}key.pem`,
    ],
    {
      stdio: ["ignore", "ignore", "pipe"],
      env: { ...process.env, XDG_STATE_HOME: path.join(dir, "state") },
    }
  );
  proxy.target = Number(new URL(await listeningOn(server.stderr!)).port);
  await eventually("the server's socket", () =>
    cli("list")
      .then(() => true)
      .catch(() => {})
  );
}

async function stop(): Promise<void> {
  const running = server;
  if (!running || running.exitCode !== null) {
    return;
  }
  await new Promise((resolve) => {
    running.once("exit", resolve);
    running.kill();
  });
}

async function cli(...args: string[]) {
  const { stdout } = await run(binary, ["--socket", socketPath, ...args]);
  return stdout;
}
const list = async (): Promise<Session[]> =>
  JSON.parse(await cli("--json", "list")) as Session[];
const create = async (...argv: string[]): Promise<string> =>
  (JSON.parse(await cli("--json", "create", "--", ...argv)) as Session).id;
const listed = async (id: string) => (await list()).find((s) => s.id === id);

async function eventually<A>(
  what: string,
  probe: () => Promise<A | undefined>,
  timeoutMs = 15_000
): Promise<A> {
  const deadline = Date.now() + timeoutMs;
  for (;;) {
    const found = await probe();
    if (found !== undefined) {
      return found;
    }
    if (Date.now() > deadline) {
      throw new Error(`timed out waiting for ${what}`);
    }
    await new Promise((resolve) => {
      setTimeout(resolve, 50);
    });
  }
}

beforeAll(async () => {
  dir = mkdtempSync(path.join(tmpdir(), "cmx-browser-"));
  socketPath = path.join(dir, "sock");
  const dist = path.join(dir, "page");
  await buildPage(dist, `${here}page/index.html`, `${here}page/main.ts`);
  page_ = pageServer(dist);
  await new Promise<void>((resolve) => {
    page_.listen(0, "127.0.0.1", resolve);
  });
  origin = `http://127.0.0.1:${(page_.address() as { port: number }).port}`;
  proxyUrl = `wss://127.0.0.1:${await proxy.listen()}/`;
  await serve();
  browser = await chromium.launch({
    ...(process.env.CHROME && { executablePath: process.env.CHROME }),
    args: ["--ignore-certificate-errors"],
  });
});

const contexts: { close(): Promise<void> }[] = [];
afterEach(async () => {
  for (const context of contexts.splice(0)) {
    await context.close().catch(() => undefined);
  }
  proxy.down = false;
  proxy.delay = 0;
});

afterAll(async () => {
  await browser?.close();
  await stop();
  await proxy.close();
  page_?.close();
  if (dir) {
    rmSync(dir, { recursive: true, force: true });
  }
});

async function opened(given?: BrowserContext): Promise<Page> {
  const context =
    given ?? (await browser.newContext({ ignoreHTTPSErrors: true }));
  contexts.push(context);
  const page = await context.newPage();
  page.on("pageerror", (err) => {
    console.error(err);
  });
  page.on("console", (message) => {
    if (message.type() === "error") {
      console.error(message.text());
    }
  });
  await page.goto(origin);
  await page.waitForFunction(() => "harness" in window);
  await page.evaluate((url) => harness().connect(url), proxyUrl);
  return page;
}

const linkOf = (page: Page, name: string) =>
  page.evaluate((n) => harness().link(n), name);

const connectedTo = (page: Page, name: string, status = "running") =>
  eventually(`${name} connected`, async () => {
    const link = await linkOf(page, name);
    return link?.state === "connected" && link.session?.status === status
      ? link
      : undefined;
  });

async function typed(page: Page, name: string, line: string): Promise<void> {
  await page.click(`#${name}`);
  await page.keyboard.type(`${line}\n`);
}

const screenOf = async (id: string) => await cli("read", "-s", id);

if (measure) {
  test("measure canvas", async () => {
    const { report } = await import("./latency.ts");
    const page = await opened();
    const { pack, draw } = await page.evaluate(() => harness().render());
    report("pack 132x42", pack);
    report("draw 132x42", draw);
  });

  test.each(["idle", "animated", "busy", "60ms RTT"])(
    "measure keyboard latency (%s)",
    async (workload) => {
      const { echo, latency } = await import("./latency.ts");
      const session = await create("python3", "-c", echo, workload);
      await eventually("raw PTY", async () =>
        (await screenOf(session)).includes("READY") ? true : undefined
      );
      if (workload === "60ms RTT") {
        proxy.delay = 30;
      }
      const page = await opened();
      await page.evaluate((id) => {
        harness().mount("echo", id);
      }, session);
      await connectedTo(page, "echo");
      await latency(page, workload);
      await cli("-s", session, "end");
    }
  );
}

test("two terminals mounted from one client share its one connection", async () => {
  const left = await create("/bin/cat");
  const right = await create("/bin/cat");
  const before = proxy.accepted;
  const page = await opened();
  await page.evaluate(
    ([l, r]) => {
      harness().mount("left", l!);
      harness().mount("right", r!);
    },
    [left, right]
  );
  await connectedTo(page, "left");
  await connectedTo(page, "right");
  expect(proxy.accepted - before).toBe(1);
  for (const id of [left, right]) {
    const { attachments } = (await listed(id))!;
    expect(attachments.map((a) => a.client.name)).toEqual(["clankermux-web"]);
  }

  await typed(page, "left", "to-the-left");
  await typed(page, "right", "to-the-right");
  await eventually("the left line", async () =>
    (await screenOf(left)).includes("to-the-left\nto-the-left")
      ? true
      : undefined
  );
  await eventually("the right line", async () =>
    (await screenOf(right)).includes("to-the-right\nto-the-right")
      ? true
      : undefined
  );
  expect(await screenOf(left)).not.toContain("to-the-right");
  expect(await screenOf(right)).not.toContain("to-the-left");
  expect(proxy.accepted - before).toBe(1);
  await page.context().close();
});

test("a lost connection: each terminal resumes, and the events missed meanwhile are replayed", async () => {
  const left = await create("/bin/cat");
  const right = await create("/bin/cat");
  const page = await opened();
  await page.evaluate(
    ([l, r]) => {
      harness().mount("left", l!);
      harness().mount("right", r!);
    },
    [left, right]
  );
  await connectedTo(page, "left");
  await connectedTo(page, "right");
  const before = proxy.accepted;

  proxy.cut();
  await eventually("the link lost", async () =>
    (await linkOf(page, "left"))?.state === "connecting" ? true : undefined
  );
  await cli("send", "-s", left, "\x07rung-while-away", "--enter");
  await eventually("the line printed", async () =>
    (await screenOf(left)).split("rung-while-away").length > 2
      ? true
      : undefined
  );
  proxy.down = false;

  for (const name of ["left", "right"]) {
    await connectedTo(page, name);
    await eventually(`${name} resumed`, async () =>
      (await page.evaluate((n) => harness().statuses(n).at(-1), name)) ===
      "resumed"
        ? true
        : undefined
    );
  }
  expect(proxy.accepted - before).toBe(1);
  await eventually("the bell replayed", async () => {
    const events = await page.evaluate(() => harness().events());
    return events.some((e) => e.event === "bell" && e.id === left)
      ? events
      : undefined;
  });
  expect(
    (await page.evaluate(() => harness().events())).some(
      (e) => e.event === "gap"
    )
  ).toBe(false);

  await typed(page, "right", "after-the-resume");
  await eventually("the line typed after", async () =>
    (await screenOf(right)).includes("after-the-resume\nafter-the-resume")
      ? true
      : undefined
  );
  await page.context().close();
});

test("a server restart: the terminals come back to their restored sessions, and the gap is told", async () => {
  const left = await create("/bin/cat");
  const right = await create("/bin/cat");
  const page = await opened();
  await page.evaluate(
    ([l, r]) => {
      harness().mount("left", l!);
      harness().mount("right", r!);
    },
    [left, right]
  );
  await connectedTo(page, "left");
  await connectedTo(page, "right");

  await stop();
  await serve();
  expect((await listed(left))?.status).toBe("restored");
  await connectedTo(page, "left", "restored");
  await connectedTo(page, "right", "restored");
  await eventually("the gap", async () =>
    (await page.evaluate(() => harness().events())).some(
      (e) => e.event === "gap"
    )
      ? true
      : undefined
  );
  await page.context().close();
});

const KITTY_DISAMBIGUATE = "\\033[>1u";

test("under the kitty keyboard protocol, shifted symbols reach the program as typed", async () => {
  const session = await create(
    "/bin/sh",
    "-c",
    `printf '${KITTY_DISAMBIGUATE}'; stty raw -echo; printf ready; dd bs=1 count=4 2>/dev/null | od -An -tx1; exec cat`
  );
  const page = await opened();
  await page.evaluate((s) => {
    harness().mount("only", s);
  }, session);
  await connectedTo(page, "only");
  await eventually("the terminal raw", async () =>
    (await screenOf(session)).includes("ready") ? true : undefined
  );
  await page.click("#only");
  await page.keyboard.down("Shift");
  for (const key of ["Semicolon", "Quote", "Digit1"]) {
    await page.keyboard.press(key);
  }
  await page.keyboard.up("Shift");
  await page.keyboard.press("Enter");
  await eventually("the bytes printed", async () =>
    (await screenOf(session)).replaceAll(/\s+/gu, " ").includes("3a 22 21 0d")
      ? true
      : undefined
  );
  await page.context().close();
});

test("the input method anchors at the cursor and stays visible while composing", async () => {
  const session = await create("/bin/sh", "-c", "printf abcdef; exec cat");
  const page = await opened();
  await page.evaluate((s) => {
    harness().mount("only", s);
  }, session);
  await connectedTo(page, "only");
  await eventually("the input element at the cursor", () =>
    page.evaluate(() => {
      const canvas = document.querySelector<HTMLCanvasElement>("#only")!;
      const input = canvas.nextElementSibling as HTMLTextAreaElement;
      input.dispatchEvent(
        new KeyboardEvent("keydown", { code: "KeyA", key: "Process" })
      );
      const cell = canvas.getBoundingClientRect();
      const at = input.getBoundingClientRect();
      return input.style.left !== "" &&
        at.top === cell.top &&
        at.left > cell.left &&
        at.left < cell.right
        ? true
        : undefined;
    })
  );
  await page.focus("#only");
  const input = page.getByRole("textbox", { name: "Terminal input" });
  const opacity = () => input.evaluate((el) => getComputedStyle(el).opacity);
  expect(await opacity()).toBe("0");
  const cdp = await page.context().newCDPSession(page);
  await cdp.send("Input.imeSetComposition", {
    text: "日本",
    selectionStart: 2,
    selectionEnd: 2,
  });
  await cdp.send("Input.dispatchKeyEvent", {
    type: "rawKeyDown",
    key: "Process",
    code: "KeyN",
    windowsVirtualKeyCode: 229,
  });
  expect(await opacity()).toBe("1");
  await cdp.send("Input.insertText", { text: "日本" });
  expect(await opacity()).toBe("0");
  await page.context().close();
});

test("a selection's copy is told to the page once the clipboard has it", async () => {
  const session = await create("/bin/sh", "-c", "printf 'copyme\\n'; exec cat");
  const context = await browser.newContext({ ignoreHTTPSErrors: true });
  await context.grantPermissions(["clipboard-read", "clipboard-write"], {
    origin,
  });
  const page = await opened(context);
  await page.evaluate((s) => {
    harness().mount("only", s);
  }, session);
  await connectedTo(page, "only");
  await eventually("the word drawn", async () =>
    (await screenOf(session)).includes("copyme") ? true : undefined
  );
  const box = (await page.locator("#only").boundingBox())!;
  await page.mouse.dblclick(box.x + 10, box.y + 8);
  const copies = await eventually("the copy told", async () => {
    const told = await page.evaluate(() => harness().copies("only"));
    return told.length > 0 ? told : undefined;
  });
  expect(copies).toEqual([{ ok: true, source: "release", chars: 6 }]);
  expect(await page.evaluate(() => navigator.clipboard.readText())).toBe(
    "copyme"
  );
  await new Promise((resolve) => {
    setTimeout(resolve, 300);
  });
  expect(await page.evaluate(() => harness().copies("only"))).toHaveLength(1);
  await context.close();

  const denied = await browser.newContext({ ignoreHTTPSErrors: true });
  const target = await (
    await denied.newCDPSession(await denied.newPage())
  ).send("Target.getTargetInfo");
  await (
    await browser.newBrowserCDPSession()
  ).send("Browser.setPermission", {
    permission: { name: "clipboard-write" },
    setting: "denied",
    origin,
    browserContextId: target.targetInfo.browserContextId!,
  });
  const refused = await opened(denied);
  await refused.evaluate((s) => {
    harness().mount("only", s);
  }, session);
  await connectedTo(refused, "only");
  const at = (await refused.locator("#only").boundingBox())!;
  await refused.mouse.dblclick(at.x + 10, at.y + 8);
  const failed = await eventually("the refusal told", async () => {
    const told = await refused.evaluate(() => harness().copies("only"));
    return told.length > 0 ? told : undefined;
  });
  expect(failed).toEqual([
    {
      ok: false,
      source: "release",
      reason: "refused",
      chars: 6,
      message: expect.stringMatching(/^NotAllowedError/u) as unknown,
    },
  ]);
  await refused.context().close();
});

test("wait through the client: a match resolves it, an abort cancels it on the server", async () => {
  const session = await create("/bin/cat");
  const page = await opened();
  await page.evaluate((s) => {
    harness().mount("only", s);
  }, session);
  await connectedTo(page, "only");

  await page.evaluate(
    (s) => harness().startWait(s, { output: { text: "waited-for" } }),
    session
  );
  await typed(page, "only", "waited-for");
  const waited = await page.evaluate(() => harness().waited());
  expect(waited.reason).toBe("matched");
  expect(waited.match?.text).toBe("waited-for");

  const aborted = await page.evaluate(
    (s) => harness().wait(s, { output: { text: "never-printed" } }, 200),
    session
  );
  expect(aborted).toEqual({
    error: { name: "ClientError", kind: "server", code: "cancelled" },
  });
  const early = await page.evaluate(
    (s) => harness().wait(s, { output: { text: "never-printed" } }, 0),
    session
  );
  expect(early).toEqual({
    error: { name: "ClientError", kind: "server", code: "cancelled" },
  });
  await page.context().close();
});

test("a terminal that opted in marks its session's done record seen on focus; one that did not leaves it", async () => {
  const report = "printf '\\033]7501;state=done:id=d\\033\\\\'; exec cat";
  const optedIn = await create("/bin/sh", "-c", report);
  const left = await create("/bin/sh", "-c", report);
  for (const id of [optedIn, left]) {
    await eventually("the done record", async () =>
      (await listed(id))?.attention?.state === "done" ? true : undefined
    );
  }
  const page = await opened();
  await page.evaluate(
    ([a, b]) => {
      harness().mount("acks", a!, { ackOnFocus: true });
      harness().mount("leaves", b!);
    },
    [optedIn, left]
  );
  await connectedTo(page, "acks");
  await connectedTo(page, "leaves");

  await page.focus("#leaves");
  await new Promise((resolve) => {
    setTimeout(resolve, 300);
  });
  expect((await listed(left))?.attention?.state).toBe("done");
  expect((await listed(optedIn))?.attention?.state).toBe("done");

  await page.focus("#acks");
  await eventually("the record seen", async () =>
    (await listed(optedIn))?.attention === undefined ? true : undefined
  );
  const inspected = JSON.parse(
    await cli("--json", "inspect", "-s", optedIn)
  ) as Session;
  const record = inspected.program_status?.find((r) => r.id === "d");
  expect(record?.seen).toBe(true);
  expect((await listed(left))?.attention?.state).toBe("done");
  await page.context().close();
});

test("the client's link, the latest values a late listener gets, and close rejecting what is pending", async () => {
  const session = await create("/bin/cat");
  const page = await opened();
  await eventually("the client connected", async () =>
    (await page.evaluate(() => harness().clientLinks())).at(-1)?.state ===
    "connected"
      ? true
      : undefined
  );
  expect(await page.evaluate(() => harness().clientLinks())).toEqual([
    { state: "connecting", attempt: 1 },
    { state: "connected", session: undefined },
  ]);
  await page.evaluate((s) => {
    harness().mount("only", s);
  }, session);
  await connectedTo(page, "only");
  const latest = await page.evaluate(() => harness().latest("only"));
  expect(latest.link).toMatchObject({
    state: "connected",
    session: { id: session },
  });
  expect(latest.scroll).toBe(0);
  expect(latest.status).toBe("attached");
  expect(
    await page.evaluate((s) => harness().closedWhileWaiting(s), session)
  ).toEqual({ kind: "closed" });
  await eventually("the attachment closed", async () =>
    (await listed(session))?.attachments.length === 0 ? true : undefined
  );
});

async function heldAcknowledgementsWithoutFocus(
  session: string
): Promise<{ page: Page; draws: () => Promise<number> }> {
  await eventually("the first line", async () =>
    (await screenOf(session)).includes("first") ? true : undefined
  );
  const page = await opened();
  await page.evaluate((s) => {
    Object.defineProperty(document, "hasFocus", {
      configurable: true,
      value: () => false,
    });
    harness().holdPaints();
    harness().mount("only", s);
    const canvas = document.querySelector<HTMLCanvasElement>("#only")!;
    const ctx = canvas.getContext("2d")!;
    const fill = ctx.fillText.bind(ctx);
    ctx.fillText = (...args) => {
      canvas.dataset.draws = String(Number(canvas.dataset.draws ?? 0) + 1);
      fill(...args);
    };
  }, session);
  await connectedTo(page, "only");
  await eventually(
    "one held frame",
    async () =>
      await page.evaluate(() =>
        harness().frames().length === 1 ? true : undefined
      )
  );
  const draws = () =>
    page
      .locator("#only")
      .evaluate((el) => Number((el as HTMLCanvasElement).dataset.draws ?? 0));
  expect(await draws()).toBeGreaterThan(0);
  expect(await page.evaluate(() => harness().pendingPaints())).toBe(1);
  return { page, draws };
}

async function setVisibility(
  page: Page,
  state: DocumentVisibilityState
): Promise<void> {
  await page.evaluate((visibility) => {
    Object.defineProperty(document, "visibilityState", {
      configurable: true,
      value: visibility,
    });
    document.dispatchEvent(new Event("visibilitychange"));
  }, state);
}

test("draw immediately and wait one animation tick before accepting another frame", async () => {
  const session = await create("/bin/sh", "-c", "printf first; exec cat");
  const { page, draws } = await heldAcknowledgementsWithoutFocus(session);
  const initial = await draws();
  await cli("send", "-s", session, "second", "--enter");
  await page.waitForTimeout(100);
  expect(await page.evaluate(() => harness().frames().length)).toBe(1);
  expect(await draws()).toBe(initial);
  await page.evaluate(() => {
    harness().paint();
  });
  await eventually(
    "the frame after paint acknowledgement",
    async () =>
      await page.evaluate(() =>
        harness().frames().length === 2 ? true : undefined
      )
  );
  expect(await draws()).toBeGreaterThan(initial);
  expect(await page.evaluate(() => harness().pendingPaints())).toBe(1);
});

test("a throwing scroll listener cannot block the next frame", async () => {
  const session = await create("/bin/cat");
  const page = await opened();
  const result = await page.evaluate(async (s) => {
    const error = new Promise<string>((resolve) => {
      window.addEventListener(
        "error",
        (event) => {
          event.preventDefault();
          resolve(event.message);
        },
        { once: true }
      );
    });
    harness().holdPaints();
    harness()
      .mount("only", s)
      .onScroll(() => {
        throw new Error("scroll listener failed");
      });
    return { error: await error, pending: harness().pendingPaints() };
  }, session);
  expect(result.error).toContain("scroll listener failed");
  expect(result.pending).toBe(1);
});

test("hiding releases a pending acknowledgement and skips drawing until the full refresh", async () => {
  const session = await create("/bin/sh", "-c", "printf first; exec cat");
  const { page, draws } = await heldAcknowledgementsWithoutFocus(session);
  const initial = await draws();
  await setVisibility(page, "hidden");
  expect(await page.evaluate(() => harness().pendingPaints())).toBe(0);
  await cli("send", "-s", session, "second", "--enter");
  await page.waitForTimeout(100);
  expect(await page.evaluate(() => harness().frames().length)).toBe(1);
  expect(await draws()).toBe(initial);
  await setVisibility(page, "visible");
  await eventually(
    "a full refresh without focus",
    async () =>
      await page.evaluate(() =>
        harness().frames().length === 2 ? true : undefined
      )
  );
  expect(await page.evaluate(() => harness().frames().at(-1)!.frame.full)).toBe(
    true
  );
  expect(await draws()).toBeGreaterThan(initial);
  const acknowledgements = await page.evaluate(() => {
    const before = harness().pendingPaints();
    harness().paint();
    return [before, harness().pendingPaints()];
  });
  expect(acknowledgements).toEqual([1, 0]);
});

test("mouse tracking forwards SGR events while Shift+drag keeps local selection", async () => {
  const dragLog = path.join(dir, "mouse-drag.bin");
  const dragSession = await create(
    "/bin/sh",
    "-c",
    `stty raw -echo; printf '\\033[?1002h\\033[?1006hcopyme\\r\\n'; exec cat > '${dragLog}'`
  );
  const context = await browser.newContext({ ignoreHTTPSErrors: true });
  await context.grantPermissions(["clipboard-read", "clipboard-write"], {
    origin,
  });
  const page = await opened(context);
  await page.evaluate((s) => {
    harness().mount("only", s);
  }, dragSession);
  await connectedTo(page, "only");
  await eventually("drag mouse tracking active", async () =>
    (await screenOf(dragSession)).includes("copyme") &&
    (await page.evaluate(() => harness().mouse())) === "drag"
      ? true
      : undefined
  );

  const box = (await page.locator("#only").boundingBox())!;
  const readLog = (file: string) =>
    existsSync(file) ? readFileSync(file, "latin1") : "";

  await page.mouse.move(box.x + 12, box.y + 8);
  await page.mouse.down({ button: "left" });
  await page.mouse.move(box.x + 60, box.y + 8, { steps: 5 });
  await page.mouse.up({ button: "left" });
  await eventually("SGR left press, drag motion, and release", async () => {
    const data = readLog(dragLog);
    return /\x1B\[<0;\d+;\d+M/u.test(data) &&
      /\x1B\[<32;\d+;\d+M/u.test(data) &&
      /\x1B\[<0;\d+;\d+m/u.test(data)
      ? data
      : undefined;
  });
  expect(await page.evaluate(() => harness().copies("only"))).toEqual([]);

  await page.evaluate(() => {
    const canvas = document.querySelector<HTMLCanvasElement>("#only")!;
    canvas.addEventListener(
      "contextmenu",
      (e) => {
        canvas.dataset.contextPrevented = String(e.defaultPrevented);
      },
      { once: true }
    );
  });
  await page.mouse.click(box.x + 20, box.y + 8, { button: "right" });
  await eventually("right click suppresses the context menu", async () =>
    (await page.locator("#only").getAttribute("data-context-prevented")) ===
    "true"
      ? true
      : undefined
  );
  await eventually("SGR right click", async () => {
    const data = readLog(dragLog);
    return /\x1B\[<2;\d+;\d+M/u.test(data) && /\x1B\[<2;\d+;\d+m/u.test(data)
      ? data
      : undefined;
  });

  await page.mouse.move(box.x + 20, box.y + 8);
  await page.mouse.wheel(0, 120);
  await page.mouse.wheel(0, -120);
  await eventually("SGR wheel down and up", async () => {
    const data = readLog(dragLog);
    return /\x1B\[<65;\d+;\d+M/u.test(data) && /\x1B\[<64;\d+;\d+M/u.test(data)
      ? data
      : undefined;
  });

  const bytesBeforeShift = readLog(dragLog).length;
  await page.keyboard.down("Shift");
  await page.mouse.move(box.x + 2, box.y + 8);
  await page.mouse.down({ button: "left" });
  await page.mouse.move(box.x + 70, box.y + 8, { steps: 4 });
  await page.mouse.up({ button: "left" });
  await page.keyboard.up("Shift");
  const shiftCopies = await eventually("Shift+drag local copy", async () => {
    const told = await page.evaluate(() => harness().copies("only"));
    return told.length > 0 ? told : undefined;
  });
  expect(shiftCopies).toEqual([{ ok: true, source: "release", chars: 6 }]);
  expect(await page.evaluate(() => navigator.clipboard.readText())).toBe(
    "copyme"
  );
  await page.waitForTimeout(100);
  expect(readLog(dragLog).length).toBe(bytesBeforeShift);
  await context.close();

  const hoverLog = path.join(dir, "mouse-hover.bin");
  const hoverSession = await create(
    "/bin/sh",
    "-c",
    `stty raw -echo; printf '\\033[?1003h\\033[?1006hhover\\r\\n'; exec cat > '${hoverLog}'`
  );
  const hoverPage = await opened();
  await hoverPage.evaluate((s) => {
    harness().mount("only", s);
  }, hoverSession);
  await connectedTo(hoverPage, "only");
  await eventually("any-event mouse tracking active", async () =>
    (await hoverPage.evaluate(() => harness().mouse())) === "any"
      ? true
      : undefined
  );
  const hoverBox = (await hoverPage.locator("#only").boundingBox())!;
  await hoverPage.mouse.move(hoverBox.x + 12, hoverBox.y + 8);
  await hoverPage.mouse.move(hoverBox.x + 56, hoverBox.y + 8, { steps: 4 });
  await eventually("SGR hover motion", async () => {
    const data = readLog(hoverLog);
    return /\x1B\[<35;\d+;\d+M/u.test(data) ? data : undefined;
  });
  await hoverPage.context().close();

  const clickLog = path.join(dir, "mouse-click.bin");
  const offFlag = path.join(dir, "mouse-off.flag");
  const toggleSession = await create(
    "/bin/sh",
    "-c",
    `stty raw -echo; printf '\\033[?1000h\\033[?1006hcopyme\\r\\n'; (while [ ! -f '${offFlag}' ]; do sleep 0.05; done; printf '\\033[?1000l\\033[?1006l') & exec cat > '${clickLog}'`
  );
  const toggleContext = await browser.newContext({ ignoreHTTPSErrors: true });
  await toggleContext.grantPermissions(["clipboard-read", "clipboard-write"], {
    origin,
  });
  const togglePage = await opened(toggleContext);
  await togglePage.evaluate((s) => {
    harness().mount("only", s);
  }, toggleSession);
  await connectedTo(togglePage, "only");
  await eventually("click-only mouse tracking active", async () =>
    (await screenOf(toggleSession)).includes("copyme") &&
    (await togglePage.evaluate(() => harness().mouse())) === "click"
      ? true
      : undefined
  );
  const toggleBox = (await togglePage.locator("#only").boundingBox())!;
  await togglePage.mouse.move(toggleBox.x + 12, toggleBox.y + 8);
  await togglePage.mouse.down({ button: "left" });
  await togglePage.mouse.move(toggleBox.x + 56, toggleBox.y + 8, { steps: 4 });
  await togglePage.mouse.up({ button: "left" });
  await eventually("SGR click press and release without motion", async () => {
    const data = readLog(clickLog);
    return /\x1B\[<0;\d+;\d+M/u.test(data) && /\x1B\[<0;\d+;\d+m/u.test(data)
      ? data
      : undefined;
  });
  expect(readLog(clickLog)).not.toMatch(/\x1B\[<3[25];/u);

  writeFileSync(offFlag, "");
  await eventually("mouse tracking disabled", async () =>
    (await togglePage.evaluate(() => harness().mouse())) === "none"
      ? true
      : undefined
  );
  const bytesBeforeLocal = readLog(clickLog).length;
  await togglePage.mouse.move(toggleBox.x + 2, toggleBox.y + 8);
  await togglePage.mouse.down({ button: "left" });
  await togglePage.mouse.move(toggleBox.x + 70, toggleBox.y + 8, { steps: 4 });
  await togglePage.mouse.up({ button: "left" });
  const localCopies = await eventually(
    "local copy after disabling mouse tracking",
    async () => {
      const told = await togglePage.evaluate(() => harness().copies("only"));
      return told.length > 0 ? told : undefined;
    }
  );
  expect(localCopies).toEqual([{ ok: true, source: "release", chars: 6 }]);
  expect(await togglePage.evaluate(() => navigator.clipboard.readText())).toBe(
    "copyme"
  );
  await togglePage.waitForTimeout(100);
  expect(readLog(clickLog).length).toBe(bytesBeforeLocal);
  await toggleContext.close();
});

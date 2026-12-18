#!/usr/bin/env node
import assert from "node:assert/strict";
import { execFileSync, spawn, spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { once } from "node:events";
import { appendFileSync, existsSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, statSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { setTimeout as sleep } from "node:timers/promises";
import { pageServer } from "../../../../web/apps/client/scripts/serve.ts";
import { listeningOn } from "../../../../web/packages/clankermux/test/client/listening.ts";

const journeys = { sessions, output, status, restore, attach, browser };
const choice = process.argv[2] ?? "all";
const names = choice === "all" ? Object.keys(journeys) : [choice];
if ((choice !== "doctor" && !Object.hasOwn(journeys, names[0])) || process.argv.length > 3) {
  console.error("Usage: verify.mjs [all|doctor|sessions|output|status|restore|attach|browser]");
  process.exit(2);
}

const root = resolve(import.meta.dirname, "../../../..");
const binary = join(root, "target/release/clankermux");
const web = join(root, "web/apps/client");
const evidence = join(root, ".evidence/verify-clankermux");
mkdirSync(evidence, { recursive: true });
const run = mkdtempSync(join(evidence, new Date().toISOString().replaceAll(":", "-") + "-"));
console.log("Evidence", run);
const log = join(run, "actions.jsonl");
const record = (entry) => appendFileSync(log, JSON.stringify({ time: new Date(), ...entry }) + "\n");
const git = (...args) => execFileSync("git", args, { cwd: root, encoding: "utf8" }).trim();
const version = readFileSync(join(root, "crates/clankermux/Cargo.toml"), "utf8").match(/^version = "([^"]+)"/m)[1];
record({
  commit: git("rev-parse", "HEAD"),
  changes: git("status", "--short"),
  version,
  binarySha256: createHash("sha256").update(readFileSync(binary)).digest("hex"),
});

let interrupted;
for (const signal of ["SIGINT", "SIGTERM"]) process.on(signal, () => { interrupted = signal; });

async function until(label, probe) {
  const deadline = Date.now() + 10000;
  while (Date.now() < deadline) {
    if (interrupted) throw Error(interrupted);
    const value = await probe();
    if (value) return value;
    await sleep(40);
  }
  throw Error("Timed out waiting for " + label);
}

async function stop(child, expected = 0) {
  assert.equal(child.exitCode ?? child.signalCode, null, "process exited before shutdown");
  const exit = once(child, "close");
  child.kill("SIGTERM");
  const timer = setTimeout(() => child.kill("SIGKILL"), 8000);
  try {
    const [code, signal] = await exit;
    assert.equal(code ?? signal, expected, "unexpected shutdown result");
  } finally {
    clearTimeout(timer);
  }
}

class Lab {
  dir = mkdtempSync(join(tmpdir(), "cmx-"));
  socket = join(this.dir, "sock");
  options = { cwd: this.dir, env: { HOME: this.dir, XDG_STATE_HOME: this.dir, PATH: "/usr/bin:/bin" } };

  cli(args, expected = 0, input) {
    const argv = ["--socket", this.socket, "--json", ...args];
    const { status, stdout, stderr, error } = spawnSync(binary, argv, {
      ...this.options, input, encoding: "utf8", timeout: 12000, maxBuffer: 4 * 1024 * 1024,
    });
    record({ argv, input, status, stdout, stderr });
    if (error) throw error;
    assert.equal(status, expected, args.join(" ") + "\n" + stderr);
    if (stdout && !expected) return JSON.parse(stdout);
  }

  async spawn(args) {
    const argv = ["--socket", this.socket, ...args];
    const child = spawn(binary, argv, { ...this.options, stdio: ["ignore", "pipe", "pipe"] });
    await once(child, "spawn");
    record({ argv, pid: child.pid });
    child.once("close", (code, signal) => record({ stopped: child.pid, code, signal }));
    child.stderr.setEncoding("utf8").on("data", (stderr) => record({ pid: child.pid, stderr }));
    return child;
  }

  async start(extra = [], expected = []) {
    const daemon = await this.spawn(["serve", ...extra]);
    this.daemon = daemon;
    let ws;
    if (extra.includes("--ws")) {
      ws = await Promise.race([listeningOn(daemon.stderr), sleep(10000, null, { ref: false })]);
      assert.match(ws, /^wss:\/\/127\.0\.0\.1:\d+$/);
    } else {
      let listening = "";
      daemon.stderr.on("data", (text) => { listening += text; });
      await until("server listening", () => {
        assert.equal(daemon.exitCode ?? daemon.signalCode, null, listening);
        return listening.includes("listening on " + this.socket + "\n");
      });
    }
    assert.deepEqual(doctor(this).map((session) => session.id), expected);
    return ws;
  }

  async shutdown() {
    const daemon = this.daemon;
    this.daemon = undefined;
    if (daemon) await stop(daemon);
  }

  create(label, ...argv) {
    return this.cli(["create", "--keep", "--cwd", this.dir, "--label", label, "--", ...argv]).id;
  }

  inspect(id) {
    return this.cli(["inspect", "-s", id]);
  }

  async remove(id) {
    if (this.inspect(id).status === "running") {
      this.cli(["end", "-s", id]);
      await until("exited", () => this.inspect(id).status === "exited");
    }
    this.cli(["remove", "-s", id]);
    assert(!this.cli(["list"]).some((session) => session.id === id));
  }
}

function doctor(lab) {
  assert(lab.daemon.pid && lab.daemon.exitCode === null);
  assert(statSync(lab.socket).isSocket());
  const description = lab.cli(["api", "describe", "read"]);
  assert.equal(description.version, version);
  assert.equal(description.protocol, 2);
  assert.equal(description.method.name, "read");
  return lab.cli(["list"]);
}

async function sessions(lab) {
  const id = lab.create("source", "/bin/cat");
  assert.equal(lab.inspect("SOURCE").id, id);
  assert.equal(lab.inspect(id.slice(0, 6)).id, id);
  lab.cli(["label", "-s", id, "renamed"]);
  assert.equal(lab.inspect(id.slice(-6)).label, "renamed");
  lab.cli(["resize", "-s", "renamed", "96x32", "--policy", "fixed"]);
  const info = lab.cli(["api", "call", "inspect", JSON.stringify({ session: id })]);
  assert.deepEqual([info.cols, info.rows, info.size.policy], [96, 32, "fixed"]);
  lab.cli(["signal", "-s", id, "KILL"]);
  lab.cli(["wait", "-s", id, "--exit", "--timeout", "5s"], 137);
  assert.equal(lab.inspect(id).exit.signal, "KILL");
  await lab.remove(id);
  lab.cli(["inspect", "-s", id], 3);
  lab.cli(["create", "--cwd", lab.dir, "--wait", "--timeout", "5s", "--", "/bin/sh", "-c", "exit 7"], 7);
}

async function output(lab) {
  const cmd = "stty -echo; printf '\\033]133;C\\007\\033[1mready\\033[0m\\n\\033]133;D;0\\007'; exec /bin/cat";
  const id = lab.create("output", "/bin/sh", "-c", cmd);
  const read = (...args) => lab.cli(["read", "-s", id, ...args]);
  await until("command end", () => lab.inspect(id).command?.end);
  assert.equal(read("--scope", "last_command").text, "ready\n");
  const before = read();
  assert.deepEqual(read(), before);
  const sent = lab.cli(["send", "-s", id, "proof-42", "--enter", "--wait-match", "proof-[0-9]+", "--timeout", "5s"]);
  assert.equal(sent.wait.match.text, "proof-42");
  const after = read();
  assert(after.offset > before.offset && after.text.includes("proof-42"));
  for (const format of ["text", "vt", "html"]) {
    const history = read("--scope", "history", "--format", format);
    assert(history.text.includes("ready") && history.text.includes("proof-42"));
    if (format === "html") assert.match(history.text, /^<div/);
    if (format === "vt") assert(history.text.includes("\x1b["));
  }
  const tail = lab.cli(["tail", "-s", id, "--after", String(before.offset)]);
  assert.equal(tail.text, "proof-42\n");
  assert.equal(tail.next_offset, after.offset);
  lab.cli(["wait", "-s", id, "--match", "absent", "--timeout", "100ms"], 124);
  await lab.remove(id);

  const bytes = Buffer.from([0, 255]);
  const expected = Buffer.concat([bytes, Buffer.from("\x1b[200~x\x1b[201~")]);
  const reader = lab.create("bytes", "/bin/sh", "-c",
    "stty raw -echo; printf '\\033[?2004hready'; dd bs=1 count=" + expected.length + " 2>/dev/null | od -An -tx1");
  const screen = () => lab.cli(["read", "-s", reader]).text;
  await until("bracketed paste enabled", () => screen().includes("ready"));
  lab.cli(["send", "-s", reader, "--bytes"], 0, bytes);
  lab.cli(["send", "-s", reader, "--paste", "x"]);
  lab.cli(["wait", "-s", reader, "--exit", "--timeout", "5s"]);
  assert.equal(screen().replaceAll(/\s/g, ""), "ready" + expected.toString("hex"));
  await lab.remove(reader);
}

async function status(lab) {
  const cmd = "printf '\\033]7501;state=done:id=build\\007'; exec /bin/cat";
  const id = lab.create("job", "/bin/sh", "-c", cmd);
  const result = lab.cli(["wait", "-s", id, "--status", "done", "--timeout", "5s"]);
  assert.equal(result.record.id, "build");
  assert.equal(lab.inspect(id).attention.record, "build");
  const events = await lab.spawn(["events", "--after", "0"]);
  try {
    let stream = "";
    events.stdout.setEncoding("utf8").on("data", (stdout) => {
      record({ pid: events.pid, stdout });
      stream += stdout;
    });
    await until("replayed creation", () => stream.includes("\n"));
    const first = JSON.parse(stream.split("\n")[0]);
    assert.deepEqual([first.seq, first.event, first.session.id], [1, "session_created", id]);
    assert.deepEqual(lab.cli(["ack", "-s", id, "build"]).record_ids, ["build"]);
    const info = lab.inspect(id);
    assert.equal(info.program_status.find((r) => r.id === "build").seen, true);
    assert(!info.attention);
  } finally {
    await stop(events, "SIGTERM");
  }
  await lab.remove(id);
}

async function restore(lab) {
  const id = lab.create("saved", "/bin/cat");
  lab.cli(["send", "-s", id, "restore-42", "--enter", "--wait-match", "restore-42", "--timeout", "5s"]);
  lab.cli(["wait", "-s", id, "--quiet", "100", "--timeout", "5s"]);
  const read = () => lab.cli(["read", "-s", id, "--scope", "history"]);
  const live = read();
  assert(live.text.includes("restore-42"));
  assert.equal(live.status, "running");
  await lab.shutdown();
  const dir = join(lab.dir, "clankermux/sessions", id);
  const files = readdirSync(dir, { recursive: true });
  record({ parked: id, files });
  const snapshot = files.find((file) => file.endsWith("/snapshot.ghostsnp"));
  assert(snapshot && statSync(join(dir, snapshot)).size > 0);
  assert(files.includes(snapshot.replace("snapshot.ghostsnp", "session.json")));
  await lab.start([], [id]);
  const saved = read();
  assert.equal(saved.status, "restored");
  assert(!lab.inspect(id).pid);
  assert.equal(saved.text, live.text);
  assert.deepEqual(read(), saved);
  lab.cli(["send", "-s", id, "invalid"], 1);
  await lab.remove(id);
}

async function attach(lab) {
  const client = [binary, "--socket", lab.socket];
  const outer = lab.create("driver", ...client, "create", "--keep", "--label", "nested", "--cwd", lab.dir,
    "--attach", "--detach-key", "C-a", "--", "/bin/cat");
  const nested = await until("nested attachment", () => lab.cli(["list"]).find(
    (session) => session.label === "nested" && session.attachments.length === 1,
  ));
  const { id } = nested;
  assert(!nested.attachments[0].read_only);
  const screen = (session) => lab.cli(["read", "-s", session]).text;
  lab.cli(["send", "-s", outer, "native-42", "--enter"]);
  await until("native echoes", () => screen(id).includes("native-42\nnative-42\n") && screen(outer).includes("native-42"));
  const viewer = lab.create("watch", ...client, "attach", "--read-only", "-s", id);
  const watch = await until("read-only attachment", () => lab.inspect(id).attachments.find((a) => a.read_only));
  await until("initial snapshot", () => screen(viewer).includes("native-42"));
  lab.cli(["send", "-s", outer, "viewer-42", "--enter"]);
  await until("live output", () => screen(viewer).includes("viewer-42"));
  lab.cli(["detach", "-s", id, String(watch.channel), "--reason", "verification complete"]);
  await until("viewer exit", () => lab.inspect(viewer).status === "exited");
  assert.deepEqual(lab.inspect(id).attachments.map((a) => a.channel), [nested.attachments[0].channel]);
  lab.cli(["send", "-s", outer, "survivor-42", "--enter"]);
  await until("writer still attached", () => screen(id).includes("survivor-42\nsurvivor-42\n"));
  lab.cli(["send", "-s", outer, "--keys", "ctrl+a", "d"]);
  await until("driver exit", () => lab.inspect(outer).status === "exited");
  assert.equal(lab.inspect(outer).exit.code, 0);
  await until("local detach", () => lab.inspect(id).attachments.length === 0);
  assert.equal(lab.inspect(id).status, "running");
  for (const session of [outer, viewer, id]) await lab.remove(session);
}

function echoesVisible(rows) {
  const canvas = document.querySelector("#screen");
  const height = canvas.height / rows;
  const { data } = canvas.getContext("2d").getImageData(0, 0, canvas.width, 2 * height);
  const background = "rgb(" + data.slice(0, 3).join(", ") + ")";
  if (background !== getComputedStyle(document.body).backgroundColor) return false;
  const pixels = new Uint32Array(data.buffer);
  const first = pixels.subarray(0, pixels.length / 2);
  return first.some((pixel) => pixel !== first[0]) && first.every((pixel, i) => pixel === pixels[i + first.length]);
}

async function browser(lab) {
  const { chromium } = createRequire(join(web, "package.json"))("playwright-core");
  const site = pageServer();
  site.listen(0, "127.0.0.1");
  await once(site, "listening");
  let chrome;
  try {
    const origin = "http://127.0.0.1:" + site.address().port;
    const tls = join(root, "web/packages/clankermux/test/client/fixtures/tls");
    const ws = await lab.start(["--ws", "127.0.0.1:0", "--origin", origin,
      "--tls-cert", join(tls, "cert.pem"), "--tls-key", join(tls, "key.pem")]);
    const id = lab.create("shared-proof", "/bin/cat");
    const url = origin + "/?ws=" + encodeURIComponent(ws);
    chrome = await chromium.launch({
      executablePath: process.env.CHROME, handleSIGINT: false, args: ["--ignore-certificate-errors"],
    });
    const errors = [];
    const open = async (address) => {
      record({ open: address });
      const page = await chrome.newPage({ colorScheme: "light", viewport: { width: 1024, height: 560 } });
      page.setDefaultTimeout(10000);
      page.on("pageerror", (err) => errors.push(err.message));
      await page.goto(address);
      return page;
    };
    const page = await open(url);
    const proof = async (name) => {
      record({ screen: name, url: page.url(), aria: await page.locator("body").ariaSnapshot() });
      await page.screenshot({ path: join(run, name + ".png") });
    };
    const button = async (name) => {
      record({ click: name });
      await page.getByRole("button", { name, exact: true }).click();
    };
    const sessions = page.getByRole("combobox", { name: "Session" });
    await page.getByText("connected, no session", { exact: true }).waitFor();
    record({ select: id });
    await sessions.selectOption(id);
    await page.getByText("connected, running", { exact: true }).waitFor();
    assert.equal(new URL(page.url()).searchParams.get("session"), id);
    await proof("selected");
    assert(await sessions.locator('option[value=""]').isDisabled(), "the picker can hide the active session");
    const peer = await open(page.url());
    await peer.getByText("connected, running", { exact: true }).waitFor();
    await until("two viewers", () => lab.inspect(id).attachments.length === 2);
    record({ typeInSecondViewer: "shared-42", key: "Enter" });
    await peer.locator("#screen").click();
    await peer.keyboard.type("shared-42");
    await peer.keyboard.press("Enter");
    await until("two echoes", () => lab.cli(["read", "-s", id]).text.includes("shared-42\nshared-42\n"));
    const { cols, rows } = lab.inspect(id);
    await page.locator("#where").filter({ hasText: cols + "×" + rows }).waitFor();
    await page.waitForFunction(echoesVisible, rows);
    await proof("shared");
    await peer.close();
    await until("peer detached", () => lab.inspect(id).attachments.length === 1);
    record({ scheme: "dark" });
    await page.getByRole("combobox", { name: "Colour scheme" }).selectOption("dark");
    await page.locator('html[data-scheme="dark"]').waitFor();
    await page.waitForFunction(echoesVisible, rows);
    await proof("dark");
    const screen = (session) => lab.cli(["read", "-s", session]).text;
    record({ whileCreating: ["early42", "refocus42"] });
    lab.daemon.kill("SIGSTOP");
    try {
      await button("New session");
      await page.keyboard.type("early42");
      const box = await page.locator("#screen").boundingBox();
      await page.mouse.click(box.x + 10, box.y + 10);
      await page.keyboard.type("refocus42");
      for (const control of [sessions, page.locator("#new"), page.locator("#end"), page.locator("#remove")]) {
        assert(await control.isDisabled());
      }
      await proof("creating");
    } finally {
      lab.daemon.kill("SIGCONT");
    }
    await page.waitForFunction((old) => {
      const selected = document.querySelector("#sessions").value;
      return selected && selected !== old && document.querySelector("#link").textContent === "connected, running";
    }, id);
    const created = await sessions.inputValue();
    assert.equal(new URL(page.url()).searchParams.get("session"), created);
    assert.equal(lab.inspect(created).status, "running");
    assert.equal(lab.inspect(id).status, "running");
    record({ typeInNewSession: "ready42" });
    await page.keyboard.type("ready42");
    await until("new terminal received input", () => screen(created).includes("ready42"));
    assert.doesNotMatch(screen(id), /early42|refocus42|ready42/);
    assert.doesNotMatch(screen(created), /early42|refocus42/);
    await proof("new-session");
    await button("End");
    await until("new shell exited", () => lab.inspect(created).status === "exited");
    await sessions.locator('option[value="' + created + '"]').waitFor({ state: "detached", timeout: 25000 });
    assert.equal(await sessions.inputValue(), "");
    assert.equal(new URL(page.url()).searchParams.has("session"), false);
    await sessions.selectOption(id);
    await page.getByText("connected, running", { exact: true }).waitFor();
    await button("End");
    await until("exited", () => lab.inspect(id).status === "exited");
    await sessions.locator("option:checked").filter({ hasText: "(exited)" }).waitFor({ state: "attached" });
    assert.equal(new URL(page.url()).searchParams.get("session"), id);
    await proof("exited");
    await button("Remove");
    await sessions.locator("option").filter({ hasText: "shared-proof" }).waitFor({ state: "detached" });
    assert.equal(new URL(page.url()).searchParams.has("session"), false);
    assert.equal(new URL(page.url()).searchParams.get("ws"), ws);
    assert.deepEqual(lab.cli(["list"]), []);
    await proof("empty");
    assert.deepEqual(errors, []);
  } finally {
    site.close();
    await chrome?.close();
  }
}

for (const name of names) {
  const lab = new Lab();
  record({ start: name, scratch: lab.dir });
  try {
    if (name !== "browser") await lab.start();
    if (name !== "doctor") await journeys[name](lab);
    if (interrupted) throw Error(interrupted);
  } catch (error) {
    record({ failed: name, error: error.stack });
    throw error;
  } finally {
    try {
      await lab.shutdown();
    } finally {
      rmSync(lab.dir, { recursive: true, force: true });
      assert(!existsSync(lab.dir));
      record({ cleaned: name });
    }
  }
  record({ passed: name });
  console.log("PASS", name);
}

assert(statSync(log).size > 0);
writeFileSync(join(run, "passed.json"), JSON.stringify(names, null, 2) + "\n");

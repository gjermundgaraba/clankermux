import { readFileSync } from "node:fs";

import { Ajv2020 } from "ajv/dist/2020.js";
import { afterAll, beforeAll, expect, expectTypeOf, test } from "vitest";

import { Connection, hello } from "../../src/client/connection.ts";
import { UnixSocketTransport } from "../../src/control/index.ts";
import type { OutputMatch, SendInput } from "../../src/control/index.ts";
import { VERSION } from "../../src/proto/index.ts";
import type { Catalog, ResizeParams, Until } from "../../src/proto/index.ts";
import { vectors } from "../proto/messages.ts";
import { serve } from "./server.ts";
import type { Served } from "./server.ts";

const manifest = readFileSync(
  new URL("../../../../../crates/clankermux/Cargo.toml", import.meta.url),
  "utf-8"
);
const serverRelease = /^version = "(.+)"$/mu.exec(manifest)?.[1];

let served: Served;
let conn: Connection;
let catalog: Catalog;

beforeAll(async () => {
  served = await serve();
  conn = await Connection.connect(
    await UnixSocketTransport.connect(served.socket),
    hello("test")
  );
  catalog = await conn.describe();
});

afterAll(async () => {
  conn?.close();
  await served?.stop();
});

// `uint64` and the like are schemars' notes on Rust's integer types.
const ajv = new Ajv2020({ strict: false, validateFormats: false });

function validator(schema: unknown): (value: unknown) => boolean {
  const root =
    typeof schema === "boolean"
      ? schema
      : { ...(schema as object), $defs: catalog.$defs };
  const validate = ajv.compile(root);
  return (value) => validate(value);
}

test("describe answers this protocol and the server's release", async () => {
  expect(catalog.protocol).toBe(VERSION);
  expect(catalog.version).toBe(serverRelease);
  const one = await conn.describe("send");
  expect(one.method).toEqual(catalog.methods.find((m) => m.name === "send"));
  await expect(conn.describe("write")).rejects.toMatchObject({
    server: { code: "invalid_request" },
  });
});

test("every method's examples pass its schemas, and an undefined field fails", () => {
  for (const method of catalog.methods) {
    const params = validator(method.params);
    const result = validator(method.result);
    for (const example of method.examples) {
      expect(params(example.params), `${method.name} params`).toBe(true);
      expect(result(example.result), `${method.name} result`).toBe(true);
      expect(
        params({ ...(example.params as object), extra: 1 }),
        `${method.name} strict`
      ).toBe(false);
      expect(
        result({ ...(example.result as object), extra: 1 }),
        `${method.name} open`
      ).toBe(true);
    }
  }
});

function schemaOf(name: string): unknown {
  const [kind, variant] = name.split("/") as [string, string];
  if (kind === "params") {
    return catalog.methods.find((m) => m.name === variant.split("-")[0])
      ?.params;
  }
  const frame = catalog.frames.find((f) => f.name.toLowerCase() === kind);
  if (frame) {
    return frame.schema;
  }
  const type = kind.charAt(0).toUpperCase() + kind.slice(1);
  return Object.hasOwn(catalog.$defs, type)
    ? { $ref: `#/$defs/${type}` }
    : undefined;
}

test("send and output conditions agree on exclusive inputs across types, schemas and server", async () => {
  const send = validator(schemaOf("params/send"));
  const output = validator(catalog.$defs.OutputMatch);
  const session = "s";
  for (const input of [
    { text: "" },
    { keys: ["enter"], paste: false },
    { data: "YQ==", paste: true },
  ] satisfies SendInput[]) {
    expect(send({ session, ...input })).toBe(true);
  }
  for (const match of [
    { text: "ok" },
    { regex: "ok" },
  ] satisfies OutputMatch[]) {
    expect(output(match)).toBe(true);
  }

  expectTypeOf({}).not.toExtend<SendInput>();
  expectTypeOf<{ text: string; keys: string[] }>().not.toExtend<SendInput>();
  expectTypeOf<{ keys: string[]; paste: true }>().not.toExtend<SendInput>();
  expectTypeOf<{ text: string; regex: string }>().not.toExtend<OutputMatch>();

  for (const input of [
    {},
    { text: "ok", keys: ["enter"] },
    { data: "", text: "" },
    { keys: ["enter"], paste: true },
    { text: "ok", unknown: true },
  ]) {
    const params = { session, ...input };
    expect(send(params)).toBe(false);
    await expect(conn.call("send", params)).rejects.toMatchObject({
      code: "invalid_request",
    });
  }
  for (const match of [
    {},
    { text: "ok", regex: "ok" },
    { text: "ok", unknown: true },
  ]) {
    expect(output(match)).toBe(false);
    await expect(
      conn.call("wait", { session, until: { output: match } })
    ).rejects.toMatchObject({ code: "invalid_request" });
  }
});

test("wait and resize require at least one valid option", async () => {
  const session = "s";
  const wait = validator(schemaOf("params/wait"));
  for (const until of [
    { exited: true, prompt: true },
    { quiet_ms: 0 },
    { status: { states: ["done", "error"] } },
  ] satisfies Until[]) {
    expect(wait({ session, until })).toBe(true);
  }
  expectTypeOf({}).not.toExtend<Until>();
  expectTypeOf<{ exited: false; quiet_ms: 1 }>().not.toExtend<Until>();
  expectTypeOf<{ status: { states: ["clear"] } }>().not.toExtend<Until>();
  for (const until of [
    {},
    { exited: false, quiet_ms: 1 },
    { prompt: false },
    { status: { states: ["clear"] } },
  ]) {
    expect(wait({ session, until })).toBe(false);
    await expect(conn.call("wait", { session, until })).rejects.toMatchObject({
      code: "invalid_request",
    });
  }

  const resize = validator(schemaOf("params/resize"));
  expectTypeOf({ session }).not.toExtend<ResizeParams>();
  expect(resize({ session, rows: 20, policy: "fixed" })).toBe(true);
  expect(resize({ session })).toBe(false);
  await expect(conn.call("resize", { session })).rejects.toMatchObject({
    code: "invalid_request",
  });
});

test("log reads cap max_bytes at 65536", () => {
  const tail = validator(schemaOf("params/tail"));
  const params = { session: "s", after: 0 };
  for (const method of ["record", "follow"]) {
    const validate = validator(schemaOf(`params/${method}`));
    expect(validate({ ...params, max_bytes: 65_536 })).toBe(true);
    expect(validate({ ...params, max_bytes: 65_537 })).toBe(false);
  }
  expect(tail({ ...params, max_bytes: 65_537 })).toBe(true);
});

test("every shared vector passes the schema of its frame, method or type", () => {
  for (const [name, value] of Object.entries(vectors)) {
    const schema = schemaOf(name);
    expect(schema, `${name} has a schema`).toBeTruthy();
    expect(validator(schema)(value), name).toBe(true);
  }
  for (const event of catalog.events) {
    const schema = validator(event.schema);
    for (const example of event.examples) {
      const { seq: _seq, ...body } = example as { seq: number };
      expect(schema(body), event.name).toBe(true);
    }
  }
});

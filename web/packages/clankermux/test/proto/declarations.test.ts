import { deepStrictEqual } from "node:assert";
import path from "node:path";

import * as ts from "typescript/unstable/ast";
import { API } from "typescript/unstable/async";
import { expect, test } from "vitest";

import discovery from "../../../../../spec/V2/discovery.json";

type Schema =
  | boolean
  | {
      type?: string;
      $ref?: string;
      enum?: string[];
      const?: string | boolean;
      oneOf?: Schema[];
      anyOf?: Schema[];
      items?: Schema;
      properties?: Record<string, Schema>;
      required?: string[];
      additionalProperties?: Schema;
    };

function shape(schema: Schema): unknown {
  if (typeof schema === "boolean") {
    return schema;
  }
  if (schema.$ref !== undefined) {
    return { $ref: schema.$ref };
  }
  if (schema.const !== undefined) {
    return { const: schema.const };
  }
  if (schema.enum) {
    return { union: new Set(schema.enum.map((value) => ({ const: value }))) };
  }
  const alternatives = schema.oneOf ?? schema.anyOf;
  const union = alternatives && { union: new Set(alternatives.map(shape)) };
  if (schema.properties) {
    const required = new Set(schema.required);
    const fields = Object.fromEntries(
      Object.entries(schema.properties).map(([name, type]) => [
        name,
        { required: required.has(name), type: shape(type) },
      ])
    );
    return union ? { intersection: new Set([{ fields }, union]) } : { fields };
  }
  if (union) {
    return union;
  }
  switch (schema.type) {
    case "array": {
      return { items: shape(schema.items ?? true) };
    }
    case "object": {
      return { record: shape(schema.additionalProperties ?? true) };
    }
    case "integer": {
      return "number";
    }
    case "string":
    case "boolean":
    case "number": {
      return schema.type;
    }
    default: {
      throw new Error(JSON.stringify(schema));
    }
  }
}

function properties(members: readonly ts.TypeElement[]) {
  const entries = members.map((field) => {
    if (
      !ts.isPropertySignatureDeclaration(field) ||
      !ts.isIdentifier(field.name) ||
      field.modifiers
    ) {
      throw new Error(field.getText());
    }
    return [
      field.name.text,
      { required: !field.postfixToken, type: read(field.type) },
    ] as const;
  });
  const result = Object.fromEntries(entries);
  expect(Object.keys(result)).toHaveLength(members.length);
  return result;
}

function read(node: ts.TypeNode): unknown {
  if (ts.isParenthesizedTypeNode(node)) {
    return read(node.type);
  }
  if (ts.isTypeLiteralNode(node)) {
    return { fields: properties(node.members) };
  }
  if (ts.isArrayTypeNode(node)) {
    return { items: read(node.elementType) };
  }
  if (ts.isLiteralTypeNode(node)) {
    const value: unknown = ts.isStringLiteral(node.literal)
      ? node.literal.text
      : JSON.parse(node.literal.getText());
    return { const: value };
  }
  if (ts.isUnionTypeNode(node)) {
    return { union: new Set(node.types.map(read)) };
  }
  if (ts.isIntersectionTypeNode(node)) {
    return { intersection: new Set(node.types.map(read)) };
  }
  if (ts.isTypeReferenceNode(node)) {
    if (!node.typeArguments) {
      return { $ref: `#/$defs/${node.typeName.getText()}` };
    }
    if (
      node.typeName.getText() === "Record" &&
      node.typeArguments.length === 2 &&
      node.typeArguments[0]!.kind === ts.SyntaxKind.StringKeyword
    ) {
      return { record: read(node.typeArguments[1]!) };
    }
  }
  switch (node.kind) {
    case ts.SyntaxKind.StringKeyword:
    case ts.SyntaxKind.NumberKeyword:
    case ts.SyntaxKind.BooleanKeyword: {
      return node.getText();
    }
    case ts.SyntaxKind.UnknownKeyword: {
      return true;
    }
    case ts.SyntaxKind.NeverKeyword: {
      return false;
    }
    default: {
      throw new Error(node.getText());
    }
  }
}

async function declarations() {
  const api = new API();
  try {
    const config = path.resolve(import.meta.dirname, "../../tsconfig.json");
    const snapshot = await api.updateSnapshot({ openProjects: [config] });
    const { checker, program } = snapshot.getProject(config)!;
    const symbols = async (name: string) => {
      const file = (await program.getSourceFile(
        path.resolve(import.meta.dirname, "../../src/proto", name)
      ))!;
      return await checker.getExportsOfModule(
        (await checker.getSymbolAtLocation(file))!
      );
    };
    const exported = new Set(await symbols("index.ts"));
    const result = new Map<string, unknown>();
    for (const symbol of await symbols("messages.ts")) {
      expect(exported.has(symbol), symbol.name).toBe(true);
      if (
        [
          "VERSION",
          "ACKABLE_ATTENTION_STATES",
          "KEEPS_ATTACHMENT",
          "FrameType",
          "Method",
        ].includes(symbol.name)
      ) {
        continue;
      }
      expect(symbol.declarations, symbol.name).toHaveLength(1);
      const decl = (await symbol.declarations[0]!.resolve())!;
      if (
        ts.isInterfaceDeclaration(decl) &&
        !decl.heritageClauses &&
        !decl.typeParameters
      ) {
        result.set(symbol.name, { fields: properties(decl.members) });
      } else if (ts.isTypeAliasDeclaration(decl) && !decl.typeParameters) {
        result.set(symbol.name, read(decl.type));
      } else {
        throw new Error(decl.getText());
      }
    }
    return result;
  } finally {
    await api.close();
  }
}

test("exported definitions and method signatures match discovery", async () => {
  const actual = await declarations();
  const methods = Object.fromEntries(
    Object.entries(discovery.methods).map(([name, { params, result }]) => [
      name,
      { properties: { params, result }, required: ["params", "result"] },
    ])
  );
  const expected = {
    ...discovery.$defs,
    Methods: { properties: methods, required: Object.keys(methods) },
  };
  expect([...actual.keys()].toSorted()).toEqual(
    Object.keys(expected).toSorted()
  );
  for (const [name, schema] of Object.entries(expected)) {
    deepStrictEqual({ [name]: actual.get(name) }, { [name]: shape(schema) });
  }
});

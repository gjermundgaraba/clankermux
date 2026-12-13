import format from "ultracite/oxfmt";
import lint from "ultracite/oxlint/core";
import { defineConfig } from "vite-plus";

const generated = [
  "packages/clankermux/src/proto/messages.ts",
  "packages/clankermux/test/proto/messages.ts",
  "packages/clankermux/src/engine/pin.ts",
];

export default defineConfig({
  fmt: {
    ...format,
    ignorePatterns: [...format.ignorePatterns, ...generated],
  },
  lint: {
    ...lint,
    ignorePatterns: [...lint.ignorePatterns, ...generated],
    options: {
      reportUnusedDisableDirectives: "error",
      typeAware: true,
      typeCheck: true,
    },
    rules: {
      ...lint.rules,
      "import/no-cycle": "error",
      "eslint/func-style": [
        "error",
        "declaration",
        { allowArrowFunctions: true },
      ],
      "eslint/max-classes-per-file": "off",
      "eslint/no-bitwise": "off",
      "eslint/no-empty-function": ["error", { allow: ["asyncFunctions"] }],
      "eslint/no-plusplus": "off",
      "eslint/no-use-before-define": [
        "error",
        { classes: false, functions: false },
      ],
      "eslint/require-await": "off",
      "eslint/default-case": "off",
      "eslint/complexity": ["error", { max: 25, variant: "modified" }],
      "eslint/prefer-named-capture-group": "off",
      "eslint/no-nested-ternary": "off",
      "eslint/class-methods-use-this": "off",
      "promise/avoid-new": "off",
      "promise/prefer-await-to-callbacks": "off",
      "typescript/method-signature-style": "off",
      "typescript/no-non-null-assertion": "off",
      "typescript/promise-function-async": "off",
      "typescript/strict-boolean-expressions": [
        "error",
        { allowNullableString: true },
      ],
      "typescript/switch-exhaustiveness-check": [
        "error",
        { considerDefaultExhaustiveForUnions: true },
      ],
      "unicorn/no-useless-undefined": "off",
      "unicorn/custom-error-definition": "off",
      "unicorn/prefer-add-event-listener": "off",
    },
    overrides: [
      ...lint.overrides,
      {
        files: [
          "packages/clankermux/src/client/{attachment,client,connection,mount}.ts",
          "packages/clankermux/src/control/socket.ts",
          "packages/clankermux/src/engine/{terminal,render}.ts",
        ],
        rules: { "typescript/no-unsafe-type-assertion": "off" },
      },
      {
        files: [
          "packages/clankermux/src/client/{sessions,worker}.ts",
          "**/test/**",
          "apps/client/scripts/headless.mjs",
        ],
        rules: { "eslint/no-await-in-loop": "off" },
      },
      {
        files: ["packages/clankermux/src/engine/render.ts"],
        rules: { "oxc/bad-bitwise-operator": "off" },
      },
      {
        files: ["packages/clankermux/src/client/client.ts"],
        rules: { "unicorn/require-post-message-target-origin": "off" },
      },
      {
        files: ["packages/clankermux/test/client/link.test.ts"],
        rules: { "typescript/no-unsafe-class-instance-assignment": "off" },
      },
      {
        files: ["packages/clankermux/test/control/control.test.ts"],
        rules: { "unicorn/prefer-event-target": "off" },
      },
      {
        files: ["**/test/**"],
        rules: {
          "eslint/no-control-regex": "off",
          "unicorn/consistent-function-scoping": "off",
          "typescript/no-unsafe-type-assertion": "off",
          "unicorn/no-await-expression-member": "off",
          "unicorn/no-hex-escape": "off",
          "unicorn/prefer-single-call": "off",
        },
      },
      {
        files: ["apps/client/scripts/headless.mjs"],
        rules: {
          "typescript/no-unsafe-argument": "off",
          "typescript/no-unsafe-assignment": "off",
          "typescript/no-unsafe-call": "off",
          "typescript/no-unsafe-member-access": "off",
          "typescript/no-unsafe-return": "off",
        },
      },
    ],
  },
});

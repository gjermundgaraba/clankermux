export ZIG := env("ZIG", `mise which zig 2>/dev/null || echo zig`)

# Required checks for every commit.
check: check-rust check-web
    python3 scripts/check-package.py cli target/debug/clankermux
    pnpm -C web/packages/clankermux pack --silent --out ../../../target/clankermux.tgz
    python3 scripts/check-package.py npm target/clankermux.tgz
    python3 -B -m unittest discover -s scripts

check-rust:
    test "$(sed -n 's/^rust-version = "\(.*\)"/\1/p' Cargo.toml)" = "$(sed -n 's/^channel = "\(.*\)"/\1/p' rust-toolchain.toml)" || (echo "Cargo.toml's rust-version differs from rust-toolchain.toml's channel" >&2; exit 1)
    cargo fmt --all --check
    cargo xtask bindings --check
    cargo xtask protocol --check
    cargo clippy --workspace --all-targets -- -D warnings
    cargo test --workspace

_web-deps:
    pnpm -C web install --frozen-lockfile

browsers: _web-deps
    pnpm -C web/apps/client browsers

check-web: wasm fixtures _web-deps
    cargo build -p clankermux
    cd web && pnpm check && pnpm -r typecheck && pnpm -r test && pnpm -r build

# Build ghostty-vt.wasm from the vendored tree.
wasm:
    scripts/build-wasm.sh

# Snapshot fixtures encoded by the native engine for the cross-engine test.
fixtures:
    cargo run --quiet -p ghostty-vt --example encode-fixture -- web/packages/clankermux/test/engine/fixtures

# Regenerate the committed bindings.
bindings:
    cargo xtask bindings

# Render PROTOCOL.md and the web package's protocol types from the catalog and spec export.
protocol:
    cargo xtask protocol

# Re-pin libghostty-vt to a signed upstream release, such as 1.1.0.
pin version:
    scripts/pin.sh {{version}}

# Build the local release binary for the host platform.
release-build:
    cargo build --release -p clankermux
    @echo "{{justfile_directory()}}/target/release/clankermux"

# The release binary as a server for local development, under target/dev.
dev-serve: release-build
    scripts/dev-serve.sh

measure: wasm
    cargo build --release -p clankermux --bin clankermux --example measure
    target/release/examples/measure
    node web/packages/clankermux/test/measure/carriers.ts
    node web/packages/clankermux/test/measure/control.ts
    node web/packages/clankermux/test/measure/flood.ts
    node web/packages/clankermux/test/measure/frames.ts
    @printf '\n## Chromium (ms)\n\n| Workload | p50 | p95 | p99 | Frames/s | Ticks/s | Task ms/s |\n| --- | --- | --- | --- | --- | --- | --- |\n'
    cd web/apps/client && NO_COLOR=1 CLANKERMUX_MEASURE=1 pnpm exec vitest run test/browser.test.ts -t '^measure ' --silent=false

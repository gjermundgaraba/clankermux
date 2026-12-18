export const RECEIVED_OFFSET = 4;
export const SOURCE_HEADER_BYTES = 8;

// A funcref table requires a typed WASM function, not a JS function.
// (module (import "m" "r" (func $read (param i32 i32 i32 i32) (result i32)))
//         (export "r" (func $read)))
const adapter = new Uint8Array([
  0, 97, 115, 109, 1, 0, 0, 0, 1, 9, 1, 96, 4, 127, 127, 127, 127, 1, 127, 2, 7,
  1, 1, 109, 1, 114, 0, 0, 7, 5, 1, 1, 114, 0, 0,
]);

export function installSnapshotReader(
  engine: { readonly memory: Uint8Array; readonly view: DataView },
  table: WebAssembly.Table
): number {
  function read(context: number, dest: number, capacity: number, out: number) {
    const { view, memory } = engine;
    const base = context >>> 0;
    const pos = view.getUint32(base, true);
    const end = view.getUint32(base + RECEIVED_OFFSET, true);
    const n = Math.min(capacity >>> 0, end - pos);
    if (n <= 0) {
      return 0;
    }
    const start = base + SOURCE_HEADER_BYTES + pos;
    memory.copyWithin(dest >>> 0, start, start + n);
    view.setUint32(base, pos + n, true);
    view.setUint32(out >>> 0, n, true);
    return 1;
  }
  const { exports } = new WebAssembly.Instance(
    new WebAssembly.Module(adapter),
    {
      m: { r: read },
    }
  );
  return table.grow(1, exports.r);
}

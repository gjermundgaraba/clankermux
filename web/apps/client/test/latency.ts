import type { Page } from "playwright-core";

export const echo = String.raw`import os, select, sys, time, tty
tty.setraw(0)
os.write(1, b'READY')
busy = sys.argv[1] == 'busy'
deadline = time.monotonic()
tick = 0
while True:
    if select.select([0], [], [], max(0, deadline - time.monotonic()) if busy else None)[0]:
        key = os.read(0, 1)
        if not key: break
        os.write(1, b'\x1b[H' + key)
    if busy and time.monotonic() >= deadline:
        os.write(1, b'\x1b[2;1H%08d' % tick)
        tick += 1
        deadline += 1 / 80`;

export async function latency(page: Page, workload: string): Promise<void> {
  const probe = await page.evaluateHandle((animate) => {
    const ctx = document
      .querySelector<HTMLCanvasElement>("#echo")!
      .getContext("2d")!;
    let expected: string | undefined;
    let start = 0;
    let complete: (ms: number) => void;
    let result: Promise<number>;
    window.addEventListener(
      "keydown",
      (event) => {
        expected = event.key;
        start = performance.now();
        result = new Promise((resolve) => {
          complete = resolve;
        });
      },
      true
    );
    const fill = ctx.fillText.bind(ctx);
    ctx.fillText = (...args) => {
      fill(...args);
      if (args[0] === expected && args[1] === 0) {
        expected = undefined;
        complete(performance.now() - start);
      }
    };
    let ticks = 0;
    const tick = () => {
      ticks++;
      requestAnimationFrame(tick);
    };
    if (animate) {
      requestAnimationFrame(tick);
    }
    return {
      sample: () => result,
      counts: () => ({
        frames: harness().frames().length,
        ticks,
        time: performance.now(),
      }),
    };
  }, workload !== "idle");
  await page.focus("#echo");
  const cdp = await page.context().newCDPSession(page);
  await cdp.send("Performance.enable");
  const taskSeconds = async () =>
    (await cdp.send("Performance.getMetrics")).metrics.find(
      (m) => m.name === "TaskDuration"
    )!.value;
  const counts = () => probe.evaluate((p) => p.counts());
  const key = async (i: number) => {
    await page.waitForTimeout(20 + ((i * 17) % 29));
    await page.keyboard.press(String.fromCodePoint(97 + (i % 26)));
    return await probe.evaluate((p) => p.sample());
  };
  for (let i = 0; i < 5; i++) {
    await key(i);
  }
  const start = await counts();
  const cpu = await taskSeconds();
  const samples = [];
  for (let i = 5; i < 105; i++) {
    samples.push(await key(i));
  }
  const end = await counts();
  const seconds = (end.time - start.time) / 1000;
  const taskMs = (1000 * ((await taskSeconds()) - cpu)) / seconds;
  report(workload, samples, [
    (end.frames - start.frames) / seconds,
    (end.ticks - start.ticks) / seconds,
    taskMs,
  ]);
}

export function report(
  workload: string,
  samples: number[],
  rates?: [number, number, number]
): void {
  samples.sort((a, b) => a - b);
  const times = [(samples[49]! + samples[50]!) / 2, samples[94]!, samples[98]!];
  const values = [...times, ...(rates ?? [])].map((n) => n.toFixed(2));
  console.log(`| ${workload} | ${values.join(" | ")} |`);
}

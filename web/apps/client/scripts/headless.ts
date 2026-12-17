import { connectSocket } from "@gjermundgaraba/clankermux/control";
import { chromium } from "playwright-core";

const [url, socket, session, shot] = process.argv.slice(2);
if (!url || !socket || !session || !shot) {
  console.error(
    "usage: headless.ts <url> <socket> <session id> <screenshot.png>"
  );
  process.exit(2);
}

const target = new URL(url);
target.searchParams.set("session", session);
const token = `browser-ok-${crypto.randomUUID().slice(0, 8)}`;
await using browser = await chromium.launch({
  ...(process.env.CHROME && { executablePath: process.env.CHROME }),
  args: ["--ignore-certificate-errors"],
});
const page = await browser.newPage({ viewport: { width: 900, height: 500 } });
page.on("console", (msg) => {
  console.log(`console.${msg.type()}: ${msg.text()}`);
});
page.on("pageerror", console.error);

const client = await connectSocket(socket);
try {
  await page.goto(target.href);
  await page
    .locator("#status")
    .filter({ hasText: /^attached$/u })
    .waitFor({ timeout: 10_000 });
  const { offset, marker } = await client.inspect(session);
  await page.locator("#screen").focus();
  await page.keyboard.type(`echo ${token}`);
  await page.keyboard.press("Enter");
  await client.wait(
    session,
    { output: { regex: `(?s)${token}.*${token}` } },
    { after: { offset, marker }, timeout_ms: 5000 }
  );
  const { text } = await client.read(session);
  if (text.indexOf(token) === text.lastIndexOf(token)) {
    throw new Error(`typed text missing from the screen:\n${text}`);
  }
  console.log("typed text reached the session");
} finally {
  client.close();
  await page.screenshot({ path: shot, type: "png" });
  console.log(`screenshot: ${shot}`);
}

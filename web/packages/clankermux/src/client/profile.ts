import type { Profile, Scheme } from "../proto/index.ts";

const channel = (s: string) =>
  Math.min(255, Number(s)).toString(16).padStart(2, "0");

export function hexColor(value: string): string | undefined {
  const text = value.trim();
  const hex = /^#[0-9a-f]{6}$/iu.test(text);
  if (hex) {
    return text.toLowerCase();
  }
  const short = /^#[0-9a-f]{3}$/iu.test(text);
  if (short) {
    return `#${text
      .slice(1)
      .split("")
      .map((c) => c + c)
      .join("")
      .toLowerCase()}`;
  }
  const rgb = /^rgba?\(\s*(\d+)\s*[, ]\s*(\d+)\s*[, ]\s*(\d+)/u.exec(text);
  if (!rgb) {
    return undefined;
  }
  return `#${channel(rgb[1]!)}${channel(rgb[2]!)}${channel(rgb[3]!)}`;
}

export function schemeOf(colorScheme: string, prefersLight: boolean): Scheme {
  const names = colorScheme.split(/\s+/u);
  const light = names.includes("light");
  const dark = names.includes("dark");
  if (light !== dark) {
    return light ? "light" : "dark";
  }
  return prefersLight ? "light" : "dark";
}

export function profileFrom(
  colors: { fg: string; bg: string; cursor: string },
  scheme: Scheme
): Profile {
  const profile: Profile = { scheme };
  const fg = hexColor(colors.fg);
  const bg = hexColor(colors.bg);
  const cursor = hexColor(colors.cursor);
  if (fg) {
    profile.fg = fg;
  }
  if (bg) {
    profile.bg = bg;
  }
  if (cursor) {
    profile.cursor = cursor;
  }
  return profile;
}

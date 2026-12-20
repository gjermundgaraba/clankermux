from hashlib import sha256
from pathlib import Path
import re


def span(source, pattern):
    (part,) = re.findall(pattern, source, re.M | re.S)
    return part


def replace(text, old, new):
    first, last = text.split(old)
    return first + new + last


session = Path("session.rs").read_text()
terminal = Path("terminal.rs").read_text()
types = "".join(span(terminal, rf"^#\[derive\([^\n]+\]\n(?=pub enum {t} \{{).*?^}}\n")
                for t in ("ColorKind", "ColorScheme"))
orig = span(session, r"^    pub fn set_profile\(.*?^    }\n")
context = [
    orig, types,
    span(session, r"^pub fn parse_rgb\(.*?^}\n"),
    span(terminal, r"^pub fn color_scheme_report\(.*?^}\n"),
    span(terminal, r"^    pub fn set_color\(.*?^    }\n"),
    span(terminal, r"^    pub fn mode\(.*?^    }\n"),
]
if sha256("".join(context).encode()).hexdigest() != "d9a2b756b2e7b032eefa8aebb7a0c8d3fee1e04ac3afbfe3fab9a97418f79bc3":
    raise SystemExit("Review profile application, RGB parsing and scheme reports.")

body = replace(orig, "profile: &Profile", "profile: &Profile, parse: &Parse, seen: &mut Seen")
body = replace(body, "let id = self.id.clone();", "")
body = replace(body, "live.push_input(color_scheme_report(scheme), None)", "live.push_input(color_scheme_report(scheme, seen), None, seen)")
body = replace(body, 'tracing::warn!(session = id, %message, "scheme report dropped");', 'seen.dropped = Some(message);')
if body.count(".and_then(parse_rgb)") != 2:
    raise SystemExit("Review profile parsing.")
body = body.replace(".and_then(parse_rgb)", ".and_then(|value| parse_rgb(value, parse))")
Path("palette.rs").write_text("use proto::{Profile, Scheme};\n" + types + """
struct Rgb;
struct Driver;
struct Keep;
struct Channels;
struct Port;
struct Code;
struct Done;
struct Error;
struct Parse;
struct Seen {channels:Channels,dropped: Option<String>}
struct Effects {scheme:Option<ColorScheme>, bg: Option<Rgb>, keep:Keep}
impl Effects {
    fn scheme_answer(&self) -> Option<ColorScheme> { unreachable!() }
}
struct Terminal {effects:Effects,driver:Driver}
impl Terminal {
    fn handler(&self) -> &Effects { &self.effects }
    fn handler_mut(&mut self) -> &mut Effects { &mut self.effects }
    fn set_color(&mut self, _: ColorKind, _: Option<Rgb>) -> Result<(),Error> { unreachable!() }
    fn mode(&self, _: u16) -> Result<bool,Error> { unreachable!() }
}
fn parse_rgb(_: &str, _: &Parse) -> Option<Rgb> { unreachable!() }
fn default_color(_: ColorKind) -> Rgb { unreachable!() }
fn color_scheme_report(_: ColorScheme,_: &mut Seen) -> Vec<u8> { unreachable!() }
struct Live {term:Terminal,port:Port}
impl Live {
    fn push_input(&self, _:Vec<u8>, _:Option<Done>, _: &mut Seen) -> Result<(),(Code,String)> { unreachable!() }
}
enum Body {Live(Box<Live>),Parked}
struct Session {body:Body, revision:u64}
impl Session {
"""+ body + "}\n")

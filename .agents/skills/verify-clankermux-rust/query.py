from pathlib import Path
from hashlib import sha256
import re

session = Path("session.rs").read_text()
terminal = Path("terminal.rs").read_text()


def get(s, pattern):
    part, = re.findall(pattern, s, re.M | re.S)
    return part


def replace(s, old, new):
    before, after = s.split(old)
    return before + new + after


types = "".join(get(terminal, rf"^#\[derive\([^\n]+\]\n(?=pub (?:enum|struct) {t} \{{).*?^}}\n")
                for t in ("Rgb", "ColorKind", "ColorScheme", "SizeReport"))
effects = get(session, r"^pub struct Effects \{.*?^}\n")
scheme = get(session, r"^impl Effects \{\n    pub fn scheme_answer\(.*?^}\n")
handler = get(session, r"^impl Handler for Effects \{.*?(?=^    fn title_changed)")
handler = replace(handler, "impl Handler for Effects {", "impl Effects {") + "}\n"
scheme = replace(scheme, "fn scheme_answer(&self)", "fn scheme_answer(&self, shades: &Shades)")
scheme = replace(scheme, "luminance(c) < 0.5", "shades.below(c)")
handler = replace(handler, "fn color_scheme(&mut self)", "fn color_scheme(&mut self, shades: &Shades)")
handler = replace(handler, "self.scheme_answer()", "self.scheme_answer(shades)")
default = get(session, r"^pub fn default_color\(.*?^}\n")
flush = get(session, r"^    pub fn flush_effects\(.*?(?=^        if notices.is_empty)")
flush = replace(flush, "fn flush_effects(&mut self)", "fn flush_effects(&mut self, seen: &mut Observed)")
flush = replace(flush, "live.push_input(answers, None)", "live.push_input(answers, None, seen)")
flush = replace(flush, "let notices = ", "let _notices = ")
flush = replace(flush, "let mut changed = ", "let _changed = ")
flush = replace(flush, 'tracing::warn!(session = self.id, %message, "query answers dropped");', 'seen.dropped = Some(message);')
Path("query.rs").write_text("use std::num::NonZeroU32;\n" + types + """
pub struct Notice;
struct Port;
struct Seen;
pub struct Shades;
struct Code;
struct Ticket;
struct Observed { calls: Seen, dropped: Option<String> }
struct Terminal(Effects);
impl Terminal {
    fn handler_mut(&mut self) -> &mut Effects { &mut self.0 }
}
struct Live { term: Terminal, port: Port }
impl Live {
    fn push_input(&self, _: Vec<u8>, _: Option<Ticket>, _: &mut Observed) -> Result<(), (Code,String)> {
        unreachable!()
    }
}
enum Body { Live(Box<Live>), Parked }
struct Session { body: Body }
impl Shades { fn below(&self, _: Rgb) -> bool { unreachable!() } }
""" + effects + default + scheme + handler + "\nimpl Session {\n" + flush + "    }\n}\n")
luminance = get(session, r"^pub fn luminance\(.*?^}\n")
unmodified = get(session, r"^impl Effects \{\n    pub fn scheme_answer\(.*?^}\n")
Path("colors.rs").write_text("use std::num::NonZeroU32;\n" + types + """
struct Effects { scheme: Option<ColorScheme>, bg: Option<Rgb> }
""" + luminance + unmodified)

report = get(terminal, r"^                    \*out = (sys::GhosttySizeReportSize \{.*?^                    })")
if report.count("NonZeroU32::get") != 2:
    raise SystemExit("Review size projection")
report = report.replace("NonZeroU32::get", "|value| get(value)")
raw = get(terminal, r"^impl ColorScheme \{.*?^}\n")
with Path("query.rs").open("a") as f:
    f.write("use ghostty_vt_sys as sys;\nfn get(value: NonZeroU32) -> u32 { value.get() }\n" + raw)
    f.write("fn report(size: SizeReport) -> sys::GhosttySizeReportSize {\n" + report + "\n}\n")

encode = get(terminal, r"^pub fn color_scheme_report\(.*?^}\n")
encode = replace(encode, "scheme: ColorScheme", "scheme: ColorScheme, encoder: &Encoder")
encode = replace(encode, """    let result = unsafe {
        sys::ghostty_color_scheme_report_encode(
            scheme.raw(),
            buf.as_mut_ptr().cast(),
            buf.len(),
            &raw mut written,
        )
    };
    debug_assert_eq!(check(result), Ok::<(), Error>(()));""",
    "    encode(encoder, scheme.raw(), buf.len(), &mut buf, &mut written);")
with Path("query.rs").open("a") as f:
    f.write("""
pub struct Encoder;
fn encode(_: &Encoder, _: sys::GhosttyColorScheme, _: usize, _: &mut [u8; 32], _: &mut usize) {
    unreachable!()
}
""" + encode)

context = [
    types, effects, default, luminance, unmodified,
    get(session, r"^impl Handler for Effects \{.*?(?=^    fn title_changed)"),
    get(session, r"^    pub fn flush_effects\(.*?(?=^        if notices.is_empty)"),
    get(session, r"^pub struct Live \{.*?^}\n"),
    get(session, r"^pub enum Body \{.*?^}\n"),
    get(terminal, r"^        let callbacks: .*?^        ];"),
    get(terminal, r"^    pub fn handler_mut\(.*?^    }\n"),
    get(terminal, r'^    pub\(super\) unsafe extern "C" fn write_pty<.*?^    }\n'),
    get(terminal, r'^    pub\(super\) unsafe extern "C" fn color_scheme<.*?^    }\n'),
    get(terminal, r'^    pub\(super\) unsafe extern "C" fn size<.*?^    }\n'),
    raw,
]
if sha256("".join(context).encode()).hexdigest() != "365640e6c75bb0e639201a4bbc2fd5832a530c9e0b6ed0b186f2895685d407ee":
    raise SystemExit("Review query callbacks, scheme selection and answer submission.")

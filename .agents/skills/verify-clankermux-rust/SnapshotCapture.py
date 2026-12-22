from hashlib import sha256
from pathlib import Path
import re


def source(name, digest):
    data = Path(name + ".rs").read_bytes()
    if sha256(data).hexdigest() != digest:
        raise SystemExit(f"Review {name}.rs snapshot capture and excluded context")
    return data.decode()


def one(text, pattern):
    match, = re.findall(pattern, text, re.M | re.S)
    return match


session = source("session", "5938ed27660b6323b08f4ac7f937b884c21985370faf6997b301cc69bef96d96")
attach = source("attach", "8533083d92b0ff0fab390debe6f3a1300248baf7d9193c50801f874376ea8f74")
error = source("ghostty-error", "8c939eabdc07a52d16f7af5b68b7621cf575424c18d6b1b97e769ea0a4505554")
registry = source("registry", "420ac205c7fc3d28a82809cde3a3193a1463193ffbf79efbbb59b23a5234c6cb")
scrollback, continuation = one(registry, r"^    term\.set_scrollback_max_bytes\((.*?)\)\?;\n"
                                        r"    term\.set_continuation_max_bytes\((.*?)\)\?;$")
boot = one(attach, r"^    async fn bootstrap\(.*?^    }$")
retry = one(session, r"^pub\(crate\) async fn snapshot_with_retry.*?^}$")
writers = []
for method in ["output", "resize_to", "set_profile", "end"]:
    body = one(session, rf"^    [^\n]*fn {method}\(.*?^    }}$")
    write = one(body, r"^        self.revision[^\n]*;$")
    writers.append(f"    fn {method}(&mut self) {{\n{write}\n    }}")

native = Path("native.rs").read_text()
normalized = one(native, r"^    match check\(unsafe \{ sys::ghostty_snapshot_encode[^\n]*\) (\{\n.*?^    })$")
normalized = re.sub(r"^ *//[^\n]*\n", "", normalized, flags=re.M)
hit = one(retry, r"^(            if let Some\(bytes\) = registry\.snapshots\.get\(.*?\) \{\n.*?^            })$")
clock = one(session, r"^pub const SNAPSHOT_RETRY: Duration = ([^;]*);$")
encode = one(retry, r"match blocking\(.*?\) (\{\n.*?^            })$")
encode = encode.replace("tokio::time::Instant::now()", "now")
encode = encode.replace("                    let size = bytes.capacity();\n", "")
encode = encode.replace("let bytes = registry\n                        .snapshots\n                        .insert", "let published = ")
inserted = one(encode, r"^                    (return .*?;)$")
encode = encode.replace(inserted, "return Ok(Some(published));")
initial = one(session, r"^            revision: [^\n]*,$")

errors = one(error, r"^pub enum Error \{.*?^}$")
is_live = one(session, r"^    pub fn live\(.*?^    }$")
is_parked = one(session, r"^    pub fn parked\(.*?^    }$")
reset = one(boot, r"^        self.done = .*?self.last_output = .*?;$")
internal = one(boot, r"let internal = .*?Ending::Error\((ErrorCode::\w+), message\)\);")
done = one(boot, r"^            self.done = .*?;$")
recheck = one(boot, r"^            if s.parked\(\).*?^            }$")
read_park = one(boot, r"^            (\(Arc::new.*?\))$")
take = one(boot, r"^                    (\(bytes, .*?\))$")
guard = one(retry, r"^            let Some\(live\) = s.live\(\) else .*?^            };")
guard = guard.replace("Some(live)", "Some(_live)").replace("Ok(None)", "None")
request = one(retry, r"registry.snapshots.get(\(.*?\))")

path = one(boot, r"^            s.parked\(\).map.*?$")
after_read = one(boot, r"^                \.map_err.*?;$")
after_read = after_read.replace("e.to_string()", "e").replace('format!("park file unreadable: {e}")', "e")
taken = one(boot, r"^            match taken .*?^            }$")
taken = taken.replace("Ok(Some(taken)) => taken,", "Ok(Some(taken)) => Ok(taken),")
error_code = one(taken, r"return Err\(End::Frame\(Ending::Error\(\s*(\w+),\s*format!.*?;")
taken = re.sub(r"return Err\(End::Frame\(Ending::Error\(.*?;", f"return Err({error_code});", taken, flags=re.S)

def observe(block):
    return re.sub(r"\bs\.(?!revision\b)", "s.observed.", block)


path = observe(path).replace("|p| p.snapshot_path", "|_| s.snapshot_path")

Path("snapshot_capture.rs").write_text(f"""
use std::sync::Arc;
use std::time::Duration;
use proto::{{StreamCursor, ErrorCode}};
use crate::pages::{{self, Body, Live, Parked}};
use ghostty_vt::Error;

mod ghostty_vt {{
{errors}
}}

struct Session {{
    observed: pages::Session,
    revision: u64,
    snapshot_path: String,
}}

impl Session {{
    fn initial(observed: pages::Session, snapshot_path: String) -> Session {{
        Session {{ observed, snapshot_path,
{initial}
        }}
    }}
{chr(10).join(writers)}
}}

impl pages::Session {{
{is_live}
{is_parked}
}}

type Cut = (Arc<Vec<u8>>, StreamCursor, proto::Session);

struct Task {{ done: bool, last_output: Option<u64> }}
impl Task {{
    fn reset(&mut self) {{
{reset}
    }}
    fn read_park(&mut self, s: &Session, read: Result<Result<Vec<u8>, String>, String>) -> Result<Cut, ErrorCode> {{
        let internal = |_: String| {internal};
        let bytes = read
{after_read}
{done}
{observe(recheck)}
        Ok({observe(read_park)})
    }}
}}

fn path(s: &Session) -> Option<String> {{
{path}
}}

fn take(s: &Session, bytes: Arc<Vec<u8>>) -> Cut {{
    {observe(take)}
}}

fn request(s: &Session) -> Option<(&String, u64)> {{
{observe(guard)}
    Some({observe(request)})
}}

fn cache_hit(s: &Session, value: Option<Arc<Vec<u8>>>) -> Result<Option<Cut>, Error> {{
{hit.replace("registry.snapshots.get" + request, "value")}
    Ok(None)
}}

fn after_insert(s: &Session, bytes: Arc<Vec<u8>>) -> Result<Option<Cut>, Error> {{
    {inserted}
}}

fn normalized(result: Result<(), Error>, out: Vec<u8>) -> Result<Vec<u8>, Error> {{
    match result {normalized}
}}

fn settings(limits: &proto::Limits) -> (usize, usize) {{
    ({scrollback}, {continuation})
}}

fn retry_window() -> Duration {{ {clock} }}

fn encode(s: &Session, encoded: Result<Vec<u8>, ghostty_vt::Error>, size: usize, now: u64, deadline: u64)
    -> Result<Option<(String, u64, Vec<u8>, usize)>, ghostty_vt::Error> {{
    match encoded {observe(encode)}
    Ok(None)
}}

fn finish(taken: Result<Option<Cut>, ghostty_vt::Error>) -> Result<Cut, ErrorCode> {{
    let internal = |_: String| {internal};
{taken}
}}
""")

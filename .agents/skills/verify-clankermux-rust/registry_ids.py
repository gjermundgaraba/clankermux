from pathlib import Path
import re

attach = Path("attach.rs").read_text()
counter, = re.findall(r"^static NEXT_ID: .*?;$", attach, re.M)
reserve, = re.findall(r"^    let id = NEXT_ID\.fetch_add\(.*?\);$", attach, re.M)
if attach.count("NEXT_ID") != 2:
    raise SystemExit("Review the NEXT_ID reservation points")
use = reserve.replace("NEXT_ID", "next")
Path("registry_ids.rs").write_text("""use std::sync::atomic::{AtomicU64, Ordering};

""" + counter + """

fn initial() -> &'static AtomicU64 {
    &NEXT_ID
}

fn allocate(next: &AtomicU64) -> u64 {
""" + use + """
    id
}

struct Trace(u64);

impl Trace {
    fn fetch_add(&self, by: u64, order: Ordering) -> (u64, u64, Ordering) {
        (self.0, by, order)
    }
}

fn observed(next: &Trace) -> (u64, u64, Ordering) {
""" + use + """
    id
}
""")

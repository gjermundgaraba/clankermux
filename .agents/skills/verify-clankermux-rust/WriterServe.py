from pathlib import Path
import re

source = Path("attach.rs").read_text()


def section(start, stop):
    if source.count(start) != 1:
        raise SystemExit(f"Review attach.rs: expected one {start!r}")
    i = source.index(start)
    return source[i:source.index(stop, i)]


def observe(text, pattern, replacement):
    changed, n = re.subn(pattern, replacement, text)
    if n != 1:
        raise SystemExit(f"Review serve observation: {pattern}")
    return changed


received = section("impl End {", "struct Task {")
before = section("            match self.close.try_recv()", "            match self.pull()")
after = section("            match self.pull()", "\n        }\n    }")
gap = section("        if let Some(from) = gap_from {", "        for chunk in bytes[..ready].chunks(self.max_frame) {")
gap = observe(gap, r"        self.send_attached\(cursor, session, Some\(bytes.len\(\) as u64\)\);\n\Z", "")
sender = section("    fn send_json<T:", "    async fn serve")
sender = observe(sender, r"\s*fn send_json<.*\n", "")
sender = observe(sender, r"self.writer.send_json\(frame_type, (.*), body\);", r"return Some((frame_type, \1, body));")
sender = observe(sender, r"\s*}\s*\Z", "")
bootstrap = section("                    if let Err(end) = self.bootstrap(Some(", "                }\n                Pull::Idle")
chunk = section("            if self.writer.over_high_water() {\n                tokio::select! {\n                    ending = self.close.recv() => return Err", "            self.send(FrameType::Snapshot, chunk);")
chunk = observe(chunk, r"self.writer.over_high_water\(\)", "paused")
chunk = observe(chunk, r"tokio::select! \{\s*ending = self.close.recv\(\) => return Err\(End::received\(ending\)\),\s*"
                r"\(\) = self.writer.drained\(\) => \{\}\s*\}", "return true;")
bootstrap = observe(bootstrap, r"self.bootstrap\(.*\).await", "result")
bootstrap = observe(bootstrap, r"return end;", "return Some(end);")
before = before.replace("mpsc::error::TryRecvError", "mpsc::TryRecvError")
before = observe(before, r"self.close.try_recv\(\)", "close")
before = observe(before, r"            let notified = wake.notified\(\);\s*tokio::pin!\(notified\);\s*notified.as_mut\(\).enable\(\);", "")
before = observe(before, r"self.writer.over_high_water\(\)", "paused")
before = observe(before, r"tokio::select! \{\s*ending = self.close.recv\(\) => return End::received\(ending\),\s*"
                 r"\(\) = self.writer.drained\(\) => \{\}\s*\}\s*continue;", "return Step::Drain;")
before = observe(before, r"continue;", "return Step::History;")
after = observe(after, r"self.pull\(\)", "pull")
after = observe(after, r"self.writer.is_closed\(\)", "closed")
after = observe(after, r"continue;", "return Step::History;")
for signal, result in [(r",\s*\(\) = tokio::time::sleep_until\((\w+)\) => \{\}", r"Some(\1)"), ("", "None")]:
    after = observe(after, r"tokio::select! \{\s*ending = self.close.recv\(\) => return End::received\(ending\),\s*"
                    r"\(\) = notified => \{\}" + signal + r"\s*\}", f"return Step::Wake({result});")
after = observe(after, r"if let Err\(end\) = self.bootstrap\((.*)\).await \{\s*return end;\s*\}",
                r"return Step::Recover(\1);")
gap = observe(gap, r"self.send_json\(\s*(FrameType::\w+),\s*&(Gap \{[^}]*\}),\s*\);",
              r"let frame_type = \1;\n            let body = \2;\n    " + sender)


def stops(body, delimiter):
    return re.sub(r"return (End::[^;]*?)" + delimiter, r"return Step::Stop(\1)" + delimiter, body)


with Path("transfer.rs").open("a") as file:
    file.write("""
use proto::Gap;
use std::sync::mpsc;
""" + received + """
enum Step {
    Stop(End),
    Drain,
    History,
    Poll,
    Sent,
    Wake(Option<Instant>),
    Recover(Option<u64>),
}

impl Task {
    fn before_pull(&mut self, close: Result<Ending, mpsc::TryRecvError>, paused: bool) -> Step {
""" + stops(before, ",") + """
        Step::Poll
    }

    fn after_pull(&mut self, pull: Pull, closed: bool) -> Step {
""" + stops(after, ";") + """
        Step::Sent
    }
}

fn before_chunk(paused: bool) -> bool {
""" + chunk + """
    false
}

fn boot_result(result: Result<(), End>) -> Option<End> {
""" + bootstrap + """
    None
}

impl Task {
    fn gap_frame(&self, gap_from: Option<u64>, cursor: StreamCursor) -> Option<(FrameType, u32, Gap)> {
""" + gap + """
        None
    }
}
""")

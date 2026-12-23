use std::os::unix::fs::{FileExt, MetadataExt};
use std::sync::Arc;

use ghostty_vt::formatter::{self, Format, Options, Region, VtExtras};
use ghostty_vt::{ScrollbackRow, Term, Terminal, snapshot};
use proto::{ErrorCode, ReadFormat, ReadParams, ReadScope, TAIL_MAX_BYTES, TailParams};

use crate::registry::{Fail, Registry, internal};
use crate::session::{Body, Session, blocking};
use crate::vt::{Feed, Vt, prefix_len};

pub const REPLY_MARGIN: usize = 4096;

fn json_len(text: &str) -> usize {
    const BYTE_LENGTHS: [usize; 256] = {
        let mut lengths = [1; 256];
        let mut byte = 0u8;
        while byte.is_ascii() {
            lengths[byte as usize] = proto::json_char_len(byte as char);
            byte += 1;
        }
        lengths
    };
    text.bytes().map(|b| BYTE_LENGTHS[usize::from(b)]).sum()
}

fn fits_json(text: &str, budget: usize) -> bool {
    const MAX_ESCAPE_BYTES: usize = proto::json_char_len('\0');
    text.len() <= budget / MAX_ESCAPE_BYTES || (text.len() <= budget && json_len(text) <= budget)
}

fn fit_json(text: &mut String, budget: usize) -> bool {
    if fits_json(text, budget) {
        return false;
    }
    let mut kept = 0;
    let mut start = text.len();
    for line in text.split_inclusive('\n').rev() {
        let len = json_len(line);
        if kept + len > budget {
            if kept == 0 {
                for (at, ch) in line.char_indices().rev() {
                    let len = proto::json_char_len(ch);
                    if kept + len > budget {
                        break;
                    }
                    kept += len;
                    start = text.len() - line.len() + at;
                }
            }
            break;
        }
        kept += len;
        start -= line.len();
    }
    text.drain(..start);
    true
}

fn unavailable(message: &str) -> Fail {
    (ErrorCode::ScopeUnavailable, message.into())
}

struct Text {
    text: String,
    truncated: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Rows {
    Screen(usize),
    History,
    Alternate,
    LastCommand,
}

impl Rows {
    fn of(p: &ReadParams) -> Result<Rows, Fail> {
        Ok(match (p.scope.unwrap_or_default(), p.scrollback) {
            (ReadScope::Screen, history) => Rows::Screen(history.unwrap_or(0) as usize),
            (_, Some(_)) => {
                return Err((
                    ErrorCode::InvalidRequest,
                    "scrollback is for scope screen only".into(),
                ));
            }
            (ReadScope::History, None) => Rows::History,
            (ReadScope::Alternate, None) => Rows::Alternate,
            (ReadScope::LastCommand, None) => Rows::LastCommand,
        })
    }
}

fn newest_lines(mut history: String, lines: usize) -> String {
    let body = history.strip_suffix('\n').unwrap_or(&history);
    match body.rmatch_indices('\n').nth(lines - 1) {
        Some((end, _)) => history.split_off(end + 1),
        None => history,
    }
}

fn from_terminal(term: &Term, rows: Rows, format: ReadFormat, budget: usize) -> Result<Text, Fail> {
    let from = match rows {
        Rows::Screen(lines) => term.history_start(lines).map_err(internal)?,
        Rows::History => ScrollbackRow(0),
        Rows::Alternate if term.alternate_screen() => term.screen_top().map_err(internal)?,
        Rows::Alternate => {
            return Err(unavailable("the session is not on the alternate screen"));
        }
        Rows::LastCommand => unreachable!("read from the stream"),
    };
    let run = |row: ScrollbackRow| {
        formatter::format(
            term,
            Options {
                format: match format {
                    ReadFormat::Text => Format::Plain,
                    ReadFormat::Vt => Format::Vt(VtExtras {
                        hyperlink: true,
                        ..VtExtras::default()
                    }),
                    ReadFormat::Html => Format::Html,
                },
                unwrap: true,
                trim: true,
                region: Region::FromRow(row),
            },
        )
        .map(|bytes| {
            String::from_utf8(bytes)
                .unwrap_or_else(|err| String::from_utf8_lossy(err.as_bytes()).into_owned())
        })
        .map_err(internal)
    };
    if format == ReadFormat::Text {
        let mut text = if let Rows::Screen(lines) = rows
            && lines > 0
            && from.0 > 0
            && run(term.history_start(0).map_err(internal)?)?.is_empty()
        {
            newest_lines(run(ScrollbackRow(0))?, lines)
        } else {
            run(from)?
        };
        if !text.is_empty() && !text.ends_with('\n') {
            text.push('\n');
        }
        let truncated = fit_json(&mut text, budget);
        return Ok(Text { text, truncated });
    }
    let text = run(from)?;
    if fits_json(&text, budget) {
        return Ok(Text {
            text,
            truncated: false,
        });
    }
    let ScrollbackRow(screen_top) = term.screen_top().map_err(internal)?;
    let end = screen_top
        .checked_add(term.rows().into())
        .ok_or_else(|| internal(ghostty_vt::Error::LimitExceeded))?;
    let mut low = from.0;
    let mut high = end;
    let mut oversized = json_len(&text);
    let mut fitting = 0;
    let mut text = String::new();
    for probe in 0.. {
        let span = high - low;
        if span <= 1 {
            break;
        }
        let skip = if probe < 3 {
            let fraction =
                (oversized - budget).saturating_mul(span as usize) / (oversized - fitting);
            u32::try_from(fraction)
                .expect("fraction of span")
                .clamp(1, span - 1)
        } else {
            span / 2
        };
        let mid = low + skip;
        let candidate = run(ScrollbackRow(mid))?;
        let len = json_len(&candidate);
        if len <= budget {
            high = mid;
            fitting = len;
            text = candidate;
        } else {
            low = mid;
            oversized = len;
        }
    }
    Ok(Text {
        text,
        truncated: true,
    })
}

fn last_command_bytes(s: &Session) -> Result<(Vec<u8>, bool), Fail> {
    let command = s
        .commands
        .current()
        .ok_or_else(|| unavailable("no command output is marked (OSC 133 C)"))?;
    let output = command.output.expect("current commands have output");
    let Body::Live(live) = &s.body else {
        return Ok((Vec::new(), true));
    };
    let end = command.end.unwrap_or_else(|| live.stream.offset());
    let start = output.max(live.stream.retained_start());
    let bytes = live.stream.read(start, end).unwrap_or_default();
    Ok((bytes, start > output))
}

fn replay(
    bytes: &[u8],
    size: proto::Size,
    format: ReadFormat,
    scrollback_limit: usize,
    budget: usize,
) -> Result<Text, Fail> {
    let mut term = Terminal::new(size.cols, size.rows).map_err(internal)?;
    term.set_scrollback_max_bytes(scrollback_limit)
        .map_err(internal)?;
    term.vt_write(bytes);
    from_terminal(&term, Rows::History, format, budget)
}

#[derive(PartialEq, Eq)]
pub(crate) struct ReadKey {
    session: String,
    rows: Rows,
    format: ReadFormat,
    file: Option<FileStamp>,
}

#[derive(PartialEq, Eq)]
struct FileStamp {
    device: u64,
    inode: u64,
    changed: (i64, i64),
    length: u64,
}

impl FileStamp {
    fn of(file: &std::fs::File) -> Result<Self, Fail> {
        let meta = file.metadata().map_err(internal)?;
        Ok(Self {
            device: meta.dev(),
            inode: meta.ino(),
            changed: (meta.ctime(), meta.ctime_nsec()),
            length: meta.len(),
        })
    }
}

pub fn read(
    registry: &Registry,
    p: ReadParams,
) -> Result<Arc<Box<serde_json::value::RawValue>>, Fail> {
    let format = p.format.unwrap_or_default();
    let rows = Rows::of(&p)?;
    let limits = &registry.config.limits;
    let budget = proto::cap(limits.max_frame).saturating_sub(REPLY_MARGIN);
    let session = registry.get(&p.session)?;
    let s = session.lock().unwrap();
    let revision = s.revision;
    let mut key = ReadKey {
        session: p.session,
        rows,
        format,
        file: None,
    };
    if (rows == Rows::LastCommand || s.live().is_some())
        && let Some(read) = registry.reads.get(&key, revision)
    {
        return Ok(read);
    }
    let size = s.size();
    let status = s.status();
    let offset = s.cursor().offset;
    let cursor = s.live().map(|live| {
        let at = live.term.cursor();
        proto::Cursor {
            x: at.col,
            y: at.row,
        }
    });
    let Text { text, truncated } = match (rows, &s.body) {
        (Rows::LastCommand, _) => {
            let (bytes, gone) = last_command_bytes(&s)?;
            drop(s);
            let mut read =
                blocking(|| replay(&bytes, size, format, proto::cap(limits.scrollback), budget))?;
            read.truncated |= gone;
            read
        }
        (_, Body::Live(live)) => {
            let result = blocking(|| from_terminal(&live.term, rows, format, budget));
            drop(s);
            result?
        }
        (_, Body::Parked(parked)) => {
            let path = parked.snapshot_path.clone();
            drop(s);
            let file = blocking(|| {
                let file = std::fs::File::open(path).map_err(internal)?;
                key.file = Some(FileStamp::of(&file)?);
                Ok::<_, Fail>(file)
            })?;
            if let Some(read) = registry.reads.get(&key, revision) {
                return Ok(read);
            }
            blocking(|| {
                let term = match rows {
                    Rows::Screen(0) | Rows::Alternate => snapshot::decode_screen(file),
                    _ => snapshot::decode(file),
                }
                .map_err(internal)?;
                from_terminal(&term, rows, format, budget)
            })?
        }
    };
    let read = proto::Read {
        text,
        cols: size.cols,
        rows: size.rows,
        cursor,
        offset,
        status,
        truncated,
    };
    let result = serde_json::value::to_raw_value(&read).map_err(internal)?;
    let bytes = result.get().len();
    Ok(registry.reads.insert(key, revision, result, bytes))
}

fn past_end() -> Fail {
    (
        ErrorCode::InvalidRequest,
        "after is past the end of the stream".into(),
    )
}

pub fn record(registry: &Registry, p: &proto::RecordParams) -> Result<proto::Recorded, Fail> {
    let max = p.max_bytes.unwrap_or(TAIL_MAX_BYTES);
    if !(1..=TAIL_MAX_BYTES).contains(&max) {
        return Err((
            ErrorCode::InvalidRequest,
            format!("max_bytes must be between 1 and {TAIL_MAX_BYTES}"),
        ));
    }
    blocking(|| {
        let (completion, file) =
            crate::log::completed(registry.config.log_dir.as_deref(), &p.session)?;
        let end = completion.offset;
        if p.after > end {
            return Err(past_end());
        }
        let start = p.after.max(end.saturating_sub(max));
        let from = start.saturating_sub(1);
        let mut bytes = vec![0; proto::cap(end - from)];
        file.read_exact_at(&mut bytes, from).map_err(internal)?;
        let (previous, data) = bytes.split_at(usize::from(start > 0));
        let budget = proto::cap(registry.config.limits.max_frame).saturating_sub(REPLY_MARGIN);
        let mut filter = Filter::new(previous.first().copied(), false);
        let ran = filter.run([data], data.len(), budget, true);
        if ran.consumed != data.len() {
            return Err(internal("record exceeds frame budget, reduce max_bytes"));
        }
        Ok(proto::Recorded {
            exit: completion.exit,
            offset: end,
            tail: proto::Tail {
                text: filter.out,
                start_offset: start,
                next_offset: end,
                complete: true,
                truncated: start > p.after,
            },
        })
    })
}

pub fn tail(registry: &Registry, p: &TailParams) -> Result<proto::Tail, Fail> {
    let max = p.max_bytes.unwrap_or(TAIL_MAX_BYTES);
    if max == 0 {
        return Err((
            ErrorCode::InvalidRequest,
            "max_bytes must be at least 1".into(),
        ));
    }
    let budget = proto::cap(registry.config.limits.max_frame).saturating_sub(REPLY_MARGIN);
    let session = registry.get(&p.session)?;
    let s = session.lock().unwrap();
    let Body::Live(live) = &s.body else {
        let end = s.cursor().offset;
        if p.after > end {
            return Err(past_end());
        }
        return Ok(proto::Tail {
            text: String::new(),
            start_offset: end,
            next_offset: end,
            complete: true,
            truncated: p.after < end,
        });
    };
    let stream = &live.stream;
    let end = stream.offset();
    if p.after > end {
        return Err(past_end());
    }
    let start = p.after.max(stream.retained_start());
    let (first, second) = stream
        .read_slices(start, end)
        .expect("retained stream range");
    let mut filter = Filter::new(stream.byte_before(start), start > p.after);
    let Ran {
        consumed,
        unfinished,
    } = blocking(|| {
        filter.run(
            [first, second],
            proto::cap(max),
            budget,
            s.exited_at.is_some(),
        )
    });
    if consumed == 0 && !unfinished && start < end {
        return Err((
            ErrorCode::LimitExceeded,
            "sequence exceeds max_frame".into(),
        ));
    }
    let next = start + consumed as u64;
    Ok(proto::Tail {
        text: filter.out,
        start_offset: start,
        next_offset: next,
        complete: next == end || unfinished,
        truncated: start > p.after,
    })
}

#[derive(Debug, PartialEq, Eq)]
struct Ran {
    consumed: usize,
    unfinished: bool,
}

struct Filter {
    out: String,
    vt: Vt,
    utf8: Vec<u8>,
    previous: Option<u8>,
    skip_cut: bool,
    json: usize,
}

impl Filter {
    fn new(previous: Option<u8>, cut: bool) -> Self {
        Filter {
            out: String::new(),
            vt: Vt::Ground,
            utf8: Vec::new(),
            previous,
            skip_cut: cut,
            json: 0,
        }
    }

    fn run<'a>(
        &mut self,
        chunks: impl IntoIterator<Item = &'a [u8]>,
        max: usize,
        budget: usize,
        ended: bool,
    ) -> Ran {
        let done = |consumed| Ran {
            consumed,
            unfinished: false,
        };
        let mut boundary = (0, 0);
        let mut pending_cr = None;
        let mut consumed = 0;
        for mut bytes in chunks {
            while let Some((&byte, rest)) = bytes.split_first() {
                if self.vt == Vt::Ground && self.utf8.is_empty() && pending_cr.is_none() {
                    boundary = (consumed, self.out.len());
                    if !self.skip_cut {
                        if consumed >= max {
                            return done(consumed);
                        }
                        let limit = bytes.len().min(max - consumed).min(budget - self.json);
                        let n = self.plain(&bytes[..limit]);
                        if n > 0 {
                            consumed += n;
                            bytes = &bytes[n..];
                            continue;
                        }
                    }
                }
                match self.vt.feed(byte) {
                    Feed::Text => {
                        if let Some(cut) = pending_cr.take()
                            && byte != b'\n'
                        {
                            if cut >= max {
                                return done(cut);
                            }
                            boundary = (cut, self.out.len());
                        }
                        self.ground(byte);
                        if byte == b'\r' && !self.skip_cut && self.vt == Vt::Ground {
                            pending_cr = Some(consumed + 1);
                        }
                    }
                    Feed::Escape => {
                        if consumed == 0 {
                            self.previous = None;
                        }
                        self.interrupt();
                    }
                    Feed::Sequence => {
                        if self.vt == Vt::Ground
                            && self.previous == Some(b'\r')
                            && pending_cr.is_none_or(|cut| cut < max)
                        {
                            pending_cr = Some(consumed + 1);
                        }
                    }
                }
                if self.json > budget {
                    self.out.truncate(boundary.1);
                    return done(boundary.0);
                }
                consumed += 1;
                bytes = rest;
            }
        }
        if self.vt == Vt::Ground && self.utf8.is_empty() && pending_cr.is_none() {
            return done(consumed);
        }
        if !ended {
            self.out.truncate(boundary.1);
            return Ran {
                consumed: boundary.0,
                unfinished: true,
            };
        }
        if let Some(cut) = pending_cr
            && cut >= max
        {
            return done(cut);
        }
        if !self.utf8.is_empty() {
            self.utf8.clear();
            if self.json + 3 > budget {
                self.out.truncate(boundary.1);
                return done(boundary.0);
            }
            self.emit('\u{fffd}');
        }
        done(consumed)
    }

    fn plain(&mut self, bytes: &[u8]) -> usize {
        let n = prefix_len(bytes, |b| {
            (b' '..=b'~').contains(&b) && !matches!(b, b'"' | b'\\')
        });
        if n > 0 {
            let text = std::str::from_utf8(&bytes[..n]).expect("printable ASCII");
            self.out.push_str(text);
            self.json += n;
            self.previous = Some(bytes[n - 1]);
        }
        n
    }

    fn emit(&mut self, ch: char) {
        self.json += proto::json_char_len(ch);
        self.out.push(ch);
    }

    fn interrupt(&mut self) {
        if !self.utf8.is_empty() {
            self.utf8.clear();
            self.emit('\u{fffd}');
        }
        self.skip_cut = false;
    }

    fn ground(&mut self, byte: u8) {
        if !self.utf8.is_empty() {
            if (0x80..=0xbf).contains(&byte) {
                self.utf8.push(byte);
                let need = match self.utf8[0] {
                    0xc2..=0xdf => 2,
                    0xe0..=0xef => 3,
                    _ => 4,
                };
                if self.utf8.len() == need {
                    let ch = std::str::from_utf8(&self.utf8)
                        .ok()
                        .and_then(|s| s.chars().next())
                        .unwrap_or('\u{fffd}');
                    self.utf8.clear();
                    if !('\u{80}'..='\u{9f}').contains(&ch) {
                        self.emit(ch);
                    }
                }
                return;
            }
            self.utf8.clear();
            self.emit('\u{fffd}');
        }
        if self.skip_cut {
            match byte {
                b'\n' => {
                    self.skip_cut = false;
                    self.previous = Some(byte);
                    return;
                }
                _ => return,
            }
        }
        let previous = self.previous.replace(byte);
        match byte {
            b'\n' if previous == Some(b'\r') => {}
            b'\n' | b'\r' => self.emit('\n'),
            b'\t' => self.emit('\t'),
            0x00..=0x1f | 0x7f => {}
            0x20..=0x7e => self.emit(byte as char),
            0xc2..=0xf4 => self.utf8.push(byte),
            _ => self.emit('\u{fffd}'),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    #[test]
    fn fitting_keeps_the_newest_lines_or_the_tail_of_one() {
        let mut text = "aaaa\nbb\ncc\n".to_string();
        assert!(fit_json(&mut text, 8));
        assert_eq!(text, "bb\ncc\n");
        let mut text = "xxxxxxxxxx\n".to_string();
        fit_json(&mut text, 4);
        assert_eq!(text, "xx\n");
        let mut quoted = "a\"b\n".to_string();
        fit_json(&mut quoted, 3);
        assert_eq!(quoted, "b\n");
        let mut fits = "ok\n".to_string();
        assert!(!fit_json(&mut fits, 4));
    }

    fn filter(bytes: &[u8], max: usize, ended: bool) -> (String, usize, bool) {
        let mut f = Filter::new(None, false);
        let Ran {
            consumed,
            unfinished,
        } = f.run([bytes], max, usize::MAX, ended);
        (f.out, consumed, unfinished)
    }

    #[test]
    fn the_filter_keeps_text_and_drops_sequences_and_controls() {
        let bytes = b"\x1b[1;31mred\x1b[0m\r\nnext\x1b]0;title\x07\x1b]8;;http://x\x1b\\link\x1b(B\x07\x08\ttab\rover\n";
        assert_eq!(
            filter(bytes, usize::MAX, false),
            ("red\nnextlink\ttab\nover\n".into(), bytes.len(), false)
        );
        assert_eq!(filter("é\u{9b}x\x7f".as_bytes(), 99, false).0, "éx");
        assert_eq!(filter(b"a\xffb", 99, false).0, "a\u{fffd}b");
        let mut f = Filter::new(Some(b'\r'), false);
        f.run([b"\nx".as_slice()], 99, usize::MAX, false);
        assert_eq!(f.out, "x");
        assert_eq!(filter(b"50%\r\x1b[K\ndone", 99, false).0, "50%\ndone");
        assert_eq!(filter(b"a\x1b[\n1mb", 99, false).0, "a\nb");
    }

    #[test]
    fn tail_offsets_and_json_limits_are_independent_of_the_ring_split() {
        let bytes = "abc\r\nélan\x1b[31m\"x\\y\x1b[0mTAIL".as_bytes();
        let expected = "abc\nélan\"x\\yT";
        let budget = serde_json::to_vec(expected).unwrap().len() - 2;
        assert_eq!(json_len(expected), budget);
        for split in 0..=bytes.len() {
            let mut f = Filter::new(None, false);
            let result = f.run(
                [&bytes[..split], &bytes[split..]],
                usize::MAX,
                budget,
                false,
            );
            assert_eq!(f.out, expected);
            assert_eq!(
                result,
                Ran {
                    consumed: bytes.len() - 3,
                    unfinished: false
                }
            );
        }
    }

    #[test]
    fn an_escape_ends_a_pending_character() {
        assert_eq!(filter(b"a\xc3\x1b[mb", 99, false).0, "a\u{fffd}b");
        assert_eq!(filter(b"a\xe2\x82\x1b]0;t\x07b", 99, false).0, "a\u{fffd}b");
    }

    #[test]
    fn the_filter_stops_at_boundaries() {
        assert_eq!(filter(b"ab\x1b]0;ti", 99, false), ("ab".into(), 2, true));
        assert_eq!(filter(b"ab\x1b]0;ti", 99, true), ("ab".into(), 8, false));
        assert_eq!(filter(b"ab\xc3", 99, false), ("ab".into(), 2, true));
        assert_eq!(filter(b"ab\xc3", 99, true), ("ab\u{fffd}".into(), 3, false));
        assert_eq!(filter(b"abcdef", 3, false), ("abc".into(), 3, false));
        assert_eq!(filter(b"ab\x1b[31mcd", 3, false), ("ab".into(), 7, false));
        assert_eq!(
            filter(b"\x1b]52;c;aGVsbG8=\x07x", 2, false),
            (String::new(), 16, false)
        );
        let mut f = Filter::new(None, false);
        assert_eq!(
            f.run([b"ab\"c".as_slice()], 99, 3, false),
            Ran {
                consumed: 2,
                unfinished: false
            }
        );
        assert_eq!(f.out, "ab");
        for (cut, text) in [
            (&b"\xa9 rest\nnext\n"[..], "next\n"),
            (&b"aGVsbG8=\x07title\x1b[1mbold"[..], "bold"),
        ] {
            let mut f = Filter::new(None, true);
            f.run([cut], 99, usize::MAX, false);
            assert_eq!(f.out, text);
        }
    }

    #[test]
    fn pages_commit_only_the_text_before_the_returned_cursor() {
        let progress = b"progress\r\x1b[K";
        let (text, next, unfinished) = filter(progress, 99, false);
        assert_eq!((text.as_str(), next, unfinished), ("progress", 8, true));
        let mut page = Filter::new(Some(progress[next - 1]), false);
        page.run([&progress[next..], b"\nfinished"], 99, 99, false);
        assert_eq!(page.out, "\nfinished");
        assert_eq!(filter(b"a\x1b[\n1", 99, false), ("a".into(), 1, true));
        let mut f = Filter::new(None, false);
        let page = f.run([b"a\x1b[\n\t1m".as_slice()], 99, 3, false);
        assert_eq!((f.out.as_str(), page.consumed), ("a", 1));
        let mut f = Filter::new(None, true);
        let page = f.run([b"cut\nnext".as_slice()], 1, 99, false);
        assert_eq!((f.out.as_str(), page.consumed), ("", 4));
    }

    #[test]
    fn a_sequence_can_hide_the_cr_from_the_next_page() {
        let bytes = b"\x1b[\rm\n";
        assert_eq!(filter(bytes, 1, false), ("\n".into(), 5, false));
        assert_eq!(filter(&bytes[..4], 1, false), (String::new(), 0, true));
        assert_eq!(filter(&bytes[..4], 1, true), ("\n".into(), 4, false));
        assert_eq!(filter(b"\x1b\r", 1, false), (String::new(), 0, true));

        for (suffix, next) in [
            (&b"\x1b["[..], 0),
            (b"\x1b[K\x1b[\n", 0),
            (b"\x1b[\r", 4),
            (b"\x1b[\t", 4),
        ] {
            let mut page = Filter::new(None, false);
            let ran = page.run([&bytes[..4], suffix], 99, 99, false);
            assert_eq!((ran.consumed, ran.unfinished), (next, true));
            assert_eq!(page.out, if next == 0 { "" } else { "\n" });
        }

        let mut page = Filter::new(None, false);
        let ran = page.run([b"\x1b[\rm\x1b[\rm\n".as_slice()], 99, 2, true);
        assert_eq!((page.out.as_str(), ran.consumed), ("\n", 4));

        let mut page = Filter::new(None, false);
        let ran = page.run([b"\x1b[\rm\x1b[\n\tm".as_slice()], 99, 2, true);
        assert_eq!(
            (page.out.as_str(), ran.consumed, ran.unfinished),
            ("", 0, false)
        );
    }

    #[test]
    fn only_the_last_cr_waits_for_more_text() {
        assert_eq!(filter(b"\r\r\r", 3, false), ("\n\n".into(), 2, true));
        assert_eq!(filter(b"\r\r\n", 1, false), ("\n".into(), 1, false));
        assert_eq!(filter(b"\r\n", 1, false), ("\n".into(), 2, false));
        assert_eq!(filter(b"\r\x1b[Kx", 1, false), ("\n".into(), 1, false));
        assert_eq!(filter(b"\r", 1, true), ("\n".into(), 1, false));
        let mut page = Filter::new(None, false);
        let ran = page.run([b"\r\r\n".as_slice()], 3, 2, false);
        assert_eq!((page.out.as_str(), ran.consumed), ("\n", 1));
    }

    proptest! {
        #[test]
        fn tail_pages_reassemble_across_control_sequences(
            tokens in prop::collection::vec(prop::sample::select(vec![
                "a", "é", "🦀", "\t", "\n", "\r", "\r\x1b[K\n", "\x1b[31m",
                "\x1b[1\n2m", "\x1b[\rm", "\x1b[\tm", "\x1b]0;title\x07", "\x1b[m", "\\", "\"",
            ]), 1..64),
            max in 1..32usize,
            budget in 4..64usize,
            pause in 0..128usize,
            split in 0..128usize,
        ) {
            let text = tokens.concat();
            let bytes = text.as_bytes();
            let mut at = 0;
            let mut joined = String::new();
            for (end, ended) in [(pause.min(bytes.len()), false), (bytes.len(), true)] {
                while at < end {
                    let mut page = Filter::new(bytes[..at].last().copied(), false);
                    let mid = split.clamp(at, end);
                    let result = page.run([&bytes[at..mid], &bytes[mid..end]], max, budget, ended);
                    prop_assert!(serde_json::to_vec(&page.out).unwrap().len() <= budget + 2);
                    at += result.consumed;
                    joined.push_str(&page.out);
                    if result.unfinished {
                        prop_assert!(!ended);
                        break;
                    }
                    prop_assert!(result.consumed > 0);
                }
            }
            prop_assert_eq!(joined, filter(bytes, usize::MAX, true).0);
        }
    }
}

use std::time::Duration;

use proto::{CursorParams, ErrorCode, Match, StreamCursor, Until, WaitReason, Waited};
use regex::bytes::Regex;
use tokio::time::Instant;

use crate::registry::Fail;
use crate::session::{Body, Session, Shared};
use crate::vt::{Feed, Vt, prefix_len};

const MAX_PLAIN: usize = 256 * 1024;

const REGEX_REACH: usize = 64 * 1024;

enum Needle {
    Text(Vec<u8>),
    Regex(Regex),
}

pub struct Facts {
    exited: bool,
    output: Option<Needle>,
    status: Option<(Vec<proto::ProgramState>, Option<String>)>,
    prompt: bool,
    quiet: Option<Duration>,
}

impl Facts {
    pub fn new(until: Until) -> Result<Self, Fail> {
        let invalid = |m: String| (ErrorCode::InvalidRequest, m);
        let flag = |name: &str, value: Option<bool>| match value {
            None => Ok(false),
            Some(true) => Ok(true),
            Some(false) => Err(invalid(format!("until.{name} is true or absent"))),
        };
        let output = match until.output {
            None => None,
            Some(o) => Some(match (o.text, o.regex) {
                (Some(text), None) if !text.is_empty() => Needle::Text(text.into_bytes()),
                (None, Some(regex)) => Needle::Regex(
                    Regex::new(&regex).map_err(|e| invalid(format!("until.output.regex: {e}")))?,
                ),
                _ => {
                    return Err(invalid(
                        "until.output takes one of text (not empty) and regex".into(),
                    ));
                }
            }),
        };
        let status = match until.status {
            None => None,
            Some(s) => {
                if s.states.is_empty() {
                    return Err(invalid("until.status.states is empty".into()));
                }
                Some((s.states, s.record))
            }
        };
        let facts = Facts {
            exited: flag("exited", until.exited)?,
            output,
            status,
            prompt: flag("prompt", until.prompt)?,
            quiet: until.quiet_ms.map(Duration::from_millis),
        };
        if !facts.exited
            && facts.output.is_none()
            && facts.status.is_none()
            && !facts.prompt
            && facts.quiet.is_none()
        {
            return Err(invalid("until names nothing to wait for".into()));
        }
        Ok(facts)
    }
}

pub fn anchor(s: &Session, after: Option<CursorParams>) -> Result<StreamCursor, Fail> {
    let now = s.cursor();
    let Some(after) = after else {
        return Ok(now);
    };
    if after.offset > now.offset || after.marker > now.marker {
        return Err((
            ErrorCode::InvalidRequest,
            format!(
                "after {}/{} is past the session's cursor {}/{}",
                after.offset, after.marker, now.offset, now.marker
            ),
        ));
    }
    Ok(StreamCursor {
        offset: after.offset,
        marker: after.marker,
    })
}

#[derive(Default)]
struct Plain {
    vt: Vt,
    bytes: Vec<u8>,
    runs: Vec<(usize, u64)>,
    next_kept: Option<u64>,
    searched: usize,
}

impl Plain {
    fn push(&mut self, offset: u64, chunk: &[u8]) {
        self.bytes.reserve(chunk.len());
        let keep = |b| matches!(b, b'\n' | b'\t' | 0x20..=0x7e | 0x80..=0xff);
        let mut i = 0;
        while let Some(&b) = chunk.get(i) {
            let start = i;
            i += 1;
            if self.vt.feed(b) != Feed::Text || !keep(b) {
                continue;
            }
            if self.vt == Vt::Ground {
                i += prefix_len(&chunk[i..], keep);
            }
            let at = offset + start as u64;
            if self.next_kept != Some(at) {
                self.runs.push((self.bytes.len(), at));
            }
            self.bytes.extend_from_slice(&chunk[start..i]);
            self.next_kept = Some(offset + i as u64);
        }
    }

    fn trim(&mut self) {
        if self.bytes.len() > MAX_PLAIN {
            self.drop_front(self.bytes.len() - MAX_PLAIN / 2);
        }
    }

    fn drop_front(&mut self, n: usize) {
        let first = self.offset_of(n);
        self.bytes.drain(..n);
        self.runs.retain(|&(i, _)| i > n);
        for run in &mut self.runs {
            run.0 -= n;
        }
        self.runs.insert(0, (0, first));
        self.searched = self.searched.saturating_sub(n);
    }

    fn offset_of(&self, index: usize) -> u64 {
        let run = self.runs.partition_point(|&(i, _)| i <= index) - 1;
        let (start, offset) = self.runs[run];
        offset + (index - start) as u64
    }

    fn find(&mut self, needle: &Needle, new: usize) -> Option<(usize, usize)> {
        match needle {
            Needle::Text(text) => {
                let found = memchr::memmem::find(&self.bytes[self.searched..], text)
                    .map(|at| (self.searched + at, self.searched + at + text.len()));
                self.searched = (self.bytes.len() + 1).saturating_sub(text.len());
                found
            }
            Needle::Regex(regex) => regex
                .find_at(&self.bytes, new.saturating_sub(REGEX_REACH))
                .map(|m| (m.start(), m.end())),
        }
    }
}

pub struct Waiter {
    facts: Facts,
    after: StreamCursor,
    status_since: u64,
    scanned: u64,
    plain: Plain,
    started: Instant,
}

struct Observation {
    output: Option<(u64, Vec<u8>)>,
    fallback: Result<Check, Fail>,
}

enum Check {
    Fired(Box<Waited>),
    Pending {
        notified: tokio::sync::futures::OwnedNotified,
        recheck_at: Option<Instant>,
    },
}

impl Waiter {
    pub fn new(facts: Facts, after: StreamCursor) -> Self {
        Waiter {
            facts,
            after,
            status_since: 0,
            scanned: after.offset,
            plain: Plain::default(),
            started: Instant::now(),
        }
    }

    pub fn for_send(facts: Facts, s: &Session) -> Self {
        Waiter {
            status_since: s.records.tick(),
            ..Waiter::new(facts, s.cursor())
        }
    }

    fn observe(&self, s: &Session, deadline: Option<Instant>) -> Observation {
        Observation {
            output: self.unscanned(s),
            fallback: self.fallback(s, deadline),
        }
    }

    fn unscanned(&self, s: &Session) -> Option<(u64, Vec<u8>)> {
        self.facts.output.as_ref()?;
        let stream = &s.live()?.stream;
        let at = self.scanned.max(stream.retained_start());
        Some((at, stream.read(at, u64::MAX)?))
    }

    fn scan(&mut self, new: Option<(u64, Vec<u8>)>) -> Option<(usize, usize)> {
        let needle = self.facts.output.as_ref()?;
        let (at, chunk) = new.unwrap_or((self.scanned, Vec::new()));
        if at != self.scanned {
            self.plain = Plain::default();
        }
        let before = self.plain.bytes.len();
        self.plain.push(at, &chunk);
        self.scanned = at + chunk.len() as u64;
        let found = self.plain.find(needle, before);
        if found.is_none() {
            self.plain.trim();
        }
        found
    }

    fn resolve(&mut self, session: &Shared, pass: Observation) -> Result<Check, Fail> {
        let found = self.scan(pass.output);
        let s = session.lock().unwrap();
        if s.removed {
            return Err((ErrorCode::NoSuchSession, format!("no session {}", s.id)));
        }
        let Some((start, end)) = found else {
            return pass.fallback;
        };
        let offset = if self.plain.bytes.is_empty() {
            self.scanned
        } else {
            self.plain.offset_of(start)
        };
        let after = if end > start {
            self.plain.offset_of(end - 1) + 1
        } else {
            offset
        };
        let cursor = at(&s, after);
        drop(s);
        Ok(Check::Fired(Box::new(Waited {
            matched: Some(Match {
                text: String::from_utf8_lossy(&self.plain.bytes[start..end]).into_owned(),
                offset,
            }),
            ..fired(WaitReason::Matched, cursor)
        })))
    }

    fn fallback(&self, s: &Session, deadline: Option<Instant>) -> Result<Check, Fail> {
        let live = s.live();
        if self.facts.prompt
            && let Some(live) = live
            && let Some(&offset) = live.prompts.iter().find(|&&o| o > self.after.offset)
        {
            return Ok(Check::Fired(Box::new(fired(
                WaitReason::Prompt,
                at(s, offset),
            ))));
        }
        if let Some((states, id)) = &self.facts.status
            && let Some(record) = s
                .records
                .resolved_since(self.status_since, |r| {
                    states.contains(&r.state) && id.as_ref().is_none_or(|id| *id == r.id)
                })
                .next()
        {
            return Ok(Check::Fired(Box::new(Waited {
                record: Some(record),
                ..fired(WaitReason::Status, s.cursor())
            })));
        }
        let ended = s.exited_at.is_some() || live.is_none();
        if self.facts.exited && ended {
            return Ok(Check::Fired(Box::new(Waited {
                exit: s.exit.clone(),
                ..fired(WaitReason::Exited, s.cursor())
            })));
        }
        if ended && (self.facts.output.is_some() || self.facts.prompt || self.facts.quiet.is_some())
        {
            return Err((
                ErrorCode::NotRunning,
                "the stream has ended and nothing matched".into(),
            ));
        }
        let now = Instant::now();
        let quiet = self
            .facts
            .quiet
            .zip(live)
            .map(|(quiet, live)| self.started.max(live.last_output) + quiet);
        if quiet.is_some_and(|due| now >= due) {
            return Ok(Check::Fired(Box::new(fired(WaitReason::Quiet, s.cursor()))));
        }
        if deadline.is_some_and(|due| now >= due) {
            return Ok(Check::Fired(Box::new(fired(
                WaitReason::Timeout,
                s.cursor(),
            ))));
        }
        Ok(Check::Pending {
            notified: s.wake.clone().notified_owned(),
            recheck_at: [quiet, deadline].into_iter().flatten().min(),
        })
    }
}

fn fired(reason: WaitReason, at: StreamCursor) -> Waited {
    Waited {
        reason,
        at,
        exit: None,
        matched: None,
        record: None,
    }
}

fn at(s: &Session, offset: u64) -> StreamCursor {
    match &s.body {
        Body::Live(live) => StreamCursor {
            offset,
            marker: live.stream.seq_at(offset),
        },
        Body::Parked(_) => s.cursor(),
    }
}

pub async fn run(
    session: &Shared,
    mut waiter: Waiter,
    timeout: Option<Duration>,
) -> Result<Waited, Fail> {
    let deadline = timeout.map(|t| waiter.started + t);
    loop {
        let pass = waiter.observe(&session.lock().unwrap(), deadline);
        match waiter.resolve(session, pass)? {
            Check::Fired(result) => return Ok(*result),
            Check::Pending {
                notified,
                recheck_at,
            } => {
                let notified = tokio::task::coop::cooperative(notified);
                if let Some(due) = recheck_at {
                    let _ = tokio::time::timeout_at(due, notified).await;
                } else {
                    notified.await;
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[tokio::test]
    async fn output_arriving_during_a_search_belongs_to_the_next_observation() {
        use crate::{AbsolutePath, Registry, default_config};
        use futures_util::FutureExt;
        use serde_json::json;

        let dir = tempfile::tempdir().unwrap();
        let socket = AbsolutePath::new(&dir.path().join("sock")).unwrap();
        let mut config = default_config(socket);
        config.state_dir = dir.path().to_owned();
        let registry = Registry::new(config).unwrap();
        let id = registry
            .create(proto::CreateParams {
                argv: Some(vec!["/bin/cat".into()]),
                ..Default::default()
            })
            .unwrap()
            .id;
        let session = registry.get(&id).unwrap();
        for (poll, until) in [
            (true, json!({"output":{"text":"ready"}})),
            (false, json!({"output":{"text":"ready"}, "prompt":true})),
            (
                false,
                json!({"output":{"text":"ready"}, "status":{"states":["done"]}}),
            ),
        ] {
            let facts = Facts::new(serde_json::from_value(until).unwrap()).unwrap();
            let mut waiter = Waiter::for_send(facts, &session.lock().unwrap());
            session.lock().unwrap().output(b"prefix");
            let before = session.lock().unwrap().cursor();
            let pass = waiter.observe(&session.lock().unwrap(), poll.then_some(waiter.started));
            session
                .lock()
                .unwrap()
                .output(b"ready\x1b]133;A\x07\x1b]7501;state=done:id=t\x1b\\");
            if poll {
                let mut s = session.lock().unwrap();
                let mut size = s.size();
                size.cols += 1;
                assert!(s.apply_report(
                    proto::Viewport {
                        size,
                        intent: None,
                        profile: None
                    },
                    crate::session::Source::Resize,
                ));
            }
            match waiter.resolve(&session, pass).unwrap() {
                Check::Fired(result) => {
                    assert!(poll);
                    assert_eq!(result.reason, WaitReason::Timeout);
                    assert_eq!(result.at, before);
                    waiter = Waiter::new(waiter.facts, result.at);
                }
                Check::Pending { notified, .. } => {
                    assert!(!poll);
                    assert!(notified.now_or_never().is_some());
                }
            }
            let result = run(&session, waiter, Some(Duration::ZERO)).await.unwrap();
            assert_eq!(result.reason, WaitReason::Matched);
            assert_eq!(result.matched.unwrap().offset, before.offset);
            assert_eq!(result.at.offset, before.offset + 5);
        }
        registry.stop().await;
    }

    fn plain(chunks: &[&[u8]]) -> Plain {
        let mut p = Plain::default();
        let mut offset = 100;
        for chunk in chunks {
            p.push(offset, chunk);
            offset += chunk.len() as u64;
        }
        p
    }

    #[test]
    fn plain_text_drops_sequences_and_keeps_offsets() {
        let p = plain(&[
            b"a\x1b[31mb\x1b]0;title\x07c\r\n",
            b"\x1b[",
            b"0md\x1bP+q\x1b\\e",
        ]);
        assert_eq!(p.bytes, b"abc\nde");
        assert_eq!(p.offset_of(0), 100);
        assert_eq!(p.offset_of(1), 106);
        assert_eq!(p.offset_of(2), 117);
        assert_eq!(p.offset_of(3), 119);
        assert_eq!(p.offset_of(4), 124);
    }

    #[test]
    fn plain_text_reads_sequences_as_tail_does() {
        let p = plain(&[b"a\x1b[1\n2mb\x1b(\x1b[0mc\x1b\td\x1b[1\xc3e"]);
        assert_eq!(p.bytes, b"a\nbc\tde");
    }

    #[test]
    fn a_text_needle_is_found_across_chunks_once() {
        let mut p = plain(&[b"xxpi"]);
        let needle = Needle::Text(b"ping".to_vec());
        assert_eq!(p.find(&needle, 0), None);
        p.push(104, b"ng!");
        assert_eq!(p.find(&needle, 4), Some((2, 6)));
    }

    #[test]
    fn a_gap_starts_a_fresh_output_search_at_the_retained_offset() {
        for kind in ["text", "regex"] {
            let until = serde_json::from_value(serde_json::json!({
                "output": {(kind): "ready"}
            }))
            .unwrap();
            let mut waiter = Waiter::new(
                Facts::new(until).unwrap(),
                StreamCursor {
                    offset: 0,
                    marker: 0,
                },
            );
            let mut first = vec![b'x'; REGEX_REACH + 16];
            first.extend_from_slice(b"re\x1b]0;unfinished");
            let retained = first.len() as u64 + 120;
            assert_eq!(waiter.scan(Some((0, first))), None);
            let (start, _) = waiter
                .scan(Some((retained, b"ady!ready".to_vec())))
                .unwrap();
            assert_eq!(waiter.plain.offset_of(start), retained + 4, "{kind}");
        }
    }

    #[test]
    fn dropping_old_text_keeps_offsets() {
        let mut p = Plain::default();
        p.push(0, &vec![b'a'; MAX_PLAIN]);
        p.push(MAX_PLAIN as u64, b"\x1b[mzz");
        p.trim();
        assert!(p.bytes.len() <= MAX_PLAIN / 2 + 2);
        let z = p.bytes.len() - 2;
        assert_eq!(p.offset_of(z), MAX_PLAIN as u64 + 3);
        assert_eq!(p.offset_of(0), MAX_PLAIN as u64 - (z as u64));
    }
}

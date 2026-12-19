use ghostty_vt::snapshot::Decoder;
use ghostty_vt::{Handler, Terminal};
use proto::{
    Attached, Closed, ErrorMessage, Exit, Exited, FrameType, Gap, Resized, Resume, Session,
    Welcome, parse_output,
};

use crate::connection::{Error, Frame};

const MAX_HELD_BYTES: usize = 4 * 1024 * 1024;

pub(crate) fn keeps_attachment(code: proto::ErrorCode) -> bool {
    proto::KEEPS_ATTACHMENT.contains(&code)
}

#[derive(Debug, PartialEq, Eq)]
pub enum Action {
    Screen,
    Output(Vec<u8>),
    Resized { cols: u16, rows: u16 },
    Exited(Exit),
    Gap(Gap),
    Closed(Closed),
    Refused(ErrorMessage),
    Ended(ErrorMessage),
}

enum State<H: Handler> {
    Opening,
    Bootstrapping {
        decoder: Decoder<H>,
        held: Vec<Frame>,
        held_bytes: usize,
    },
    Streaming(Terminal<H>),
    Ended(Option<Terminal<H>>),
}

impl<H: Handler> State<H> {
    fn term(&mut self) -> Option<&mut Terminal<H>> {
        match self {
            State::Bootstrapping { decoder, .. } => decoder.terminal(),
            State::Streaming(term) => Some(term),
            State::Ended(term) => term.as_mut(),
            State::Opening => None,
        }
    }
}

pub struct Attachment<H: Handler + Default = ()> {
    incarnation: String,
    continuation: usize,
    state: State<H>,
    cursor: Resume,
    pub session: Option<Session>,
}

impl<H: Handler + Default> Default for Attachment<H> {
    fn default() -> Self {
        Self::new()
    }
}

impl<H: Handler + Default> Attachment<H> {
    pub fn new() -> Self {
        Attachment {
            incarnation: String::new(),
            continuation: 0,
            state: State::Opening,
            cursor: Resume {
                incarnation: String::new(),
                offset: 0,
                marker: 0,
            },
            session: None,
        }
    }

    /// Readies an `OPEN` on the connection `welcome` began: the cursor to
    /// resume from, when there is one to keep.
    pub fn open(&mut self, welcome: &Welcome) -> Option<Resume> {
        self.incarnation.clone_from(&welcome.incarnation);
        self.continuation = proto::cap(welcome.limits.continuation);
        self.resume()
    }

    pub fn resume(&self) -> Option<Resume> {
        match self.state {
            State::Streaming(_) => Some(self.cursor.clone()),
            _ => None,
        }
    }

    pub fn ended(&self) -> bool {
        matches!(self.state, State::Ended(_))
    }

    pub fn term(&mut self) -> Option<&mut Terminal<H>> {
        self.state.term()
    }

    fn end(&mut self) {
        let term = match std::mem::replace(&mut self.state, State::Opening) {
            State::Streaming(term) | State::Ended(Some(term)) => Some(term),
            State::Bootstrapping { decoder, .. } => decoder.into_terminal().ok(),
            State::Opening | State::Ended(None) => None,
        };
        self.state = State::Ended(term);
    }

    /// Delivers each action after its frame takes effect, before applying the
    /// next held frame. An error does not retract earlier actions.
    pub fn handle(
        &mut self,
        frame: Frame,
        emit: &mut impl FnMut(Action, Option<&mut Terminal<H>>, Option<&Session>),
    ) -> Result<(), Error> {
        let kind = frame.header.frame_type;
        match kind {
            FrameType::Attached => self.attached(frame.json()?)?,
            FrameType::Snapshot => {
                let State::Bootstrapping { decoder, .. } = &mut self.state else {
                    return Err(Error::Protocol("SNAPSHOT outside a bootstrap".into()));
                };
                decoder.push(&frame.payload);
                if decoder.terminal().is_none() {
                    if decoder.ready_available() {
                        decoder.ready().map_err(engine)?;
                        self.deliver(Action::Screen, emit);
                    }
                } else {
                    decoder.drain_pages().map_err(engine)?;
                }
            }
            FrameType::SnapshotReady => {
                let State::Bootstrapping { decoder, .. } = &mut self.state else {
                    return Err(Error::Protocol("SNAPSHOT_READY outside a bootstrap".into()));
                };
                if decoder.terminal().is_none() {
                    return Err(Error::Protocol("SNAPSHOT_READY before READY".into()));
                }
            }
            FrameType::SnapshotEnd => {
                for held in self.snapshot_end()? {
                    self.handle(held, emit)?;
                }
            }
            FrameType::Output | FrameType::Resized | FrameType::Exited => {
                if let State::Bootstrapping {
                    held, held_bytes, ..
                } = &mut self.state
                    && (!held.is_empty() || kind != FrameType::Output)
                {
                    let bytes = frame.payload.len() + size_of::<Frame>();
                    if bytes > MAX_HELD_BYTES - *held_bytes {
                        self.end();
                        return Err(Error::Desync(
                            "bootstrap stream buffer full; fresh OPEN required".into(),
                        ));
                    }
                    *held_bytes += bytes;
                    held.push(frame);
                    return Ok(());
                }
                if !matches!(
                    self.state,
                    State::Bootstrapping { .. } | State::Streaming(_)
                ) {
                    return Err(Error::Protocol(format!("{kind:?} outside the stream")));
                }
                self.stream(&frame, emit)?;
            }
            FrameType::Gap => {
                let gap: Gap = frame.json()?;
                self.state = State::Opening;
                self.deliver(Action::Gap(gap), emit);
            }
            FrameType::Closed => {
                let closed: Closed = frame.json()?;
                self.end();
                self.deliver(Action::Closed(closed), emit);
            }
            FrameType::Error => {
                let error: ErrorMessage = frame.json()?;
                if keeps_attachment(error.code) {
                    self.deliver(Action::Refused(error), emit);
                } else {
                    self.end();
                    self.deliver(Action::Ended(error), emit);
                }
            }
            other => return Err(Error::Protocol(format!("{other:?} on an attachment"))),
        }
        Ok(())
    }

    fn deliver(
        &mut self,
        action: Action,
        emit: &mut impl FnMut(Action, Option<&mut Terminal<H>>, Option<&Session>),
    ) {
        emit(action, self.state.term(), self.session.as_ref());
    }

    fn attached(&mut self, attached: Attached) -> Result<(), Error> {
        self.cursor = Resume {
            incarnation: self.incarnation.clone(),
            offset: attached.offset,
            marker: attached.marker,
        };
        self.session = Some(attached.session);
        match attached.snapshot_bytes {
            Some(_) => {
                let mut decoder = Decoder::with_handler(H::default()).map_err(engine)?;
                decoder
                    .set_max_continuation_bytes(self.continuation)
                    .map_err(engine)?;
                self.state = State::Bootstrapping {
                    decoder,
                    held: Vec::new(),
                    held_bytes: 0,
                };
            }
            None => {
                let State::Streaming(_) = self.state else {
                    return Err(Error::Protocol("resume without a terminal".into()));
                };
            }
        }
        Ok(())
    }

    fn snapshot_end(&mut self) -> Result<Vec<Frame>, Error> {
        if !matches!(self.state, State::Bootstrapping { .. }) {
            return Err(Error::Protocol("SNAPSHOT_END outside a bootstrap".into()));
        }
        let State::Bootstrapping {
            mut decoder, held, ..
        } = std::mem::replace(&mut self.state, State::Opening)
        else {
            unreachable!()
        };
        if decoder.terminal().is_none() {
            return Err(Error::Protocol("SNAPSHOT_END before READY".into()));
        }
        decoder.drain_pages().map_err(engine)?;
        if !decoder.finished() {
            return Err(Error::Protocol("SNAPSHOT_END before FINISH".into()));
        }
        let term = decoder
            .into_terminal()
            .map_err(|_| Error::Protocol("the decoder's terminal was replaced".into()))?;
        self.state = match self.session.as_ref().map(|s| s.status) {
            Some(proto::Status::Exited) => State::Ended(Some(term)),
            _ => State::Streaming(term),
        };
        Ok(held)
    }

    fn stream(
        &mut self,
        frame: &Frame,
        emit: &mut impl FnMut(Action, Option<&mut Terminal<H>>, Option<&Session>),
    ) -> Result<(), Error> {
        match frame.header.frame_type {
            FrameType::Output => {
                let (offset, bytes) = parse_output(&frame.payload)
                    .ok_or_else(|| Error::Protocol("short OUTPUT".into()))?;
                if offset != self.cursor.offset {
                    return Err(Error::Desync(format!(
                        "OUTPUT at {offset}, expected {}",
                        self.cursor.offset
                    )));
                }
                let term = self
                    .term()
                    .ok_or_else(|| Error::Protocol("OUTPUT before the terminal exists".into()))?;
                term.vt_write(bytes);
                self.cursor.offset += bytes.len() as u64;
                self.deliver(Action::Output(bytes.to_vec()), emit);
            }
            FrameType::Resized => {
                let resized: Resized = frame.json()?;
                self.check_marker(resized.seq, resized.offset)?;
                if let Some(term) = self.term() {
                    term.resize(resized.cols, resized.rows, 0, 0)
                        .map_err(engine)?;
                }
                self.deliver(
                    Action::Resized {
                        cols: resized.cols,
                        rows: resized.rows,
                    },
                    emit,
                );
            }
            FrameType::Exited => {
                let exited: Exited = frame.json()?;
                self.check_marker(exited.seq, exited.offset)?;
                self.end();
                self.deliver(Action::Exited(exited.exit), emit);
            }
            _ => unreachable!("only stream frames reach here"),
        }
        Ok(())
    }

    fn check_marker(&mut self, seq: u64, offset: u64) -> Result<(), Error> {
        if offset != self.cursor.offset || seq != self.cursor.marker + 1 {
            return Err(Error::Desync(format!(
                "marker {seq} at {offset}, expected {} at {}",
                self.cursor.marker + 1,
                self.cursor.offset
            )));
        }
        self.cursor.marker = seq;
        Ok(())
    }
}

fn engine(err: ghostty_vt::Error) -> Error {
    Error::Protocol(format!("engine: {err}"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use ghostty_vt::snapshot;
    use proto::{Limits, Status};

    impl Attachment {
        fn collect(&mut self, frame: Frame) -> Result<Vec<Action>, Error> {
            let mut actions = Vec::new();
            self.handle(frame, &mut |action, _, _| actions.push(action))?;
            Ok(actions)
        }
    }

    fn frame(frame_type: FrameType, payload: Vec<u8>) -> Frame {
        Frame::new(frame_type, 1, payload)
    }

    fn json(frame_type: FrameType, body: &impl serde::Serialize) -> Frame {
        frame(frame_type, serde_json::to_vec(body).unwrap())
    }

    fn welcome(incarnation: &str) -> Welcome {
        Welcome {
            version: proto::VERSION,
            server: proto::Peer {
                name: "test".into(),
                version: "0".into(),
            },
            engine: ghostty_vt::ENGINE.into(),
            incarnation: incarnation.into(),
            capabilities: vec![],
            limits: Limits::default(),
        }
    }

    fn session(cols: u16, rows: u16) -> Session {
        Session {
            id: "s".into(),
            label: String::new(),
            status: Status::Running,
            argv: vec![],
            cwd: String::new(),
            pid: None,
            cols,
            rows,
            title: String::new(),
            pwd: String::new(),
            on_exit: proto::OnExit::Keep,
            created_at: String::new(),
            exited_at: None,
            exit: None,
            offset: 0,
            marker: 0,
            attachments: Vec::new(),
            command: None,
            program_status: None,
            attention: None,
            size: proto::SizeInfo::default(),
        }
    }

    fn attached(offset: u64, marker: u64, bytes: &[u8]) -> Frame {
        json(
            FrameType::Attached,
            &Attached {
                offset,
                marker,
                cols: 10,
                rows: 3,
                session: session(10, 3),
                snapshot_bytes: Some(bytes.len() as u64),
            },
        )
    }

    fn text(term: &Terminal) -> String {
        let out = ghostty_vt::formatter::format(
            term,
            ghostty_vt::formatter::Options {
                trim: true,
                ..Default::default()
            },
        )
        .unwrap();
        String::from_utf8(out).unwrap()
    }

    fn snapshot_of(lines: &[u8]) -> Vec<u8> {
        let mut source = Terminal::new(10, 3).unwrap();
        source.vt_write(lines);
        snapshot::encode(&source).unwrap()
    }

    #[test]
    fn held_bootstrap_overflow_ends_without_a_resume_and_allows_fresh_open() {
        let bytes = snapshot_of(b"before");
        let ready = snapshot::ready_end(&bytes).unwrap();
        let mut a: Attachment = Attachment::new();
        a.open(&welcome("inc"));
        a.collect(attached(100, 0, &bytes)).unwrap();
        a.collect(frame(FrameType::Snapshot, bytes[..ready].to_vec()))
            .unwrap();
        a.collect(json(
            FrameType::Resized,
            &Resized {
                seq: 1,
                offset: 100,
                cols: 20,
                rows: 5,
            },
        ))
        .unwrap();
        let chunk = vec![b'x'; 64 * 1024];
        for i in 0..64 {
            let result = a.collect(frame(
                FrameType::Output,
                proto::encode_output(100 + i * chunk.len() as u64, &chunk),
            ));
            if i < 63 {
                assert_eq!(result.unwrap(), []);
            } else {
                assert!(matches!(result, Err(Error::Desync(_))));
            }
        }
        assert!(a.ended());
        assert!(a.resume().is_none());
        assert_eq!(a.term().unwrap().cols(), 10);
        assert_eq!(text(a.term().unwrap()), "before");
        a.open(&welcome("inc"));
        a.collect(attached(200, 1, &bytes)).unwrap();
        a.collect(frame(FrameType::Snapshot, bytes)).unwrap();
        a.collect(frame(FrameType::SnapshotEnd, vec![])).unwrap();
        assert_eq!(a.resume().unwrap().offset, 200);
    }

    #[test]
    fn bootstraps_holds_after_resize_and_resumes() {
        let mut source = Terminal::new(10, 3).unwrap();
        source.set_scrollback_max_bytes(10 * 1024 * 1024).unwrap();
        source.vt_write(b"oldest\r\n");
        source.vt_write(&b"history\r\n".repeat(10_000));
        source.vt_write(b"one\r\ntwo\r\n");
        let bytes = snapshot::encode(&source).unwrap();
        let ready = snapshot::ready_end(&bytes).unwrap();

        let mut a: Attachment = Attachment::new();
        a.open(&welcome("inc"));
        assert_eq!(a.collect(attached(100, 2, &bytes)).unwrap(), vec![]);
        assert_eq!(
            a.collect(frame(FrameType::Snapshot, bytes[..ready - 1].to_vec()))
                .unwrap(),
            vec![]
        );
        assert_eq!(
            a.collect(frame(FrameType::Snapshot, bytes[ready - 1..ready].to_vec()))
                .unwrap(),
            vec![Action::Screen]
        );
        assert_eq!(
            a.collect(frame(FrameType::SnapshotReady, vec![])).unwrap(),
            vec![]
        );
        let initial = text(a.term().unwrap());
        assert!(!initial.contains("oldest"));
        assert!(initial.ends_with("one\ntwo"));
        let out = proto::encode_output(100, b"x");
        assert_eq!(
            a.collect(frame(FrameType::Output, out)).unwrap(),
            vec![Action::Output(b"x".to_vec())]
        );
        let resized = Resized {
            seq: 3,
            offset: 101,
            cols: 20,
            rows: 5,
        };
        assert_eq!(
            a.collect(json(FrameType::Resized, &resized)).unwrap(),
            vec![]
        );
        assert_eq!(
            a.collect(frame(FrameType::Output, proto::encode_output(101, b"y")))
                .unwrap(),
            vec![]
        );
        assert_eq!(
            a.collect(frame(FrameType::Snapshot, bytes[ready..].to_vec()))
                .unwrap(),
            vec![]
        );
        assert_eq!(
            a.collect(frame(FrameType::SnapshotEnd, vec![])).unwrap(),
            vec![
                Action::Resized { cols: 20, rows: 5 },
                Action::Output(b"y".to_vec())
            ]
        );
        let restored = text(a.term().unwrap());
        assert!(restored.starts_with("oldest\n"));
        assert!(restored.ends_with("one\ntwo\nxy"));
        assert_eq!(a.term().unwrap().cols(), 20);
        assert_eq!(
            a.resume(),
            Some(Resume {
                incarnation: "inc".into(),
                offset: 102,
                marker: 3
            })
        );

        assert!(matches!(
            a.collect(frame(FrameType::Output, proto::encode_output(5, b"z"))),
            Err(Error::Desync(_))
        ));
        let stale = Resized {
            seq: 9,
            offset: 102,
            cols: 1,
            rows: 1,
        };
        assert!(matches!(
            a.collect(json(FrameType::Resized, &stale)),
            Err(Error::Desync(_))
        ));

        let exited = Exited {
            seq: 4,
            offset: 102,
            exit: Exit::Code { code: 0 },
        };
        assert_eq!(
            a.collect(json(FrameType::Exited, &exited)).unwrap(),
            vec![Action::Exited(Exit::Code { code: 0 })]
        );
        assert!(a.ended());
        assert_eq!(a.resume(), None);
    }

    #[test]
    fn held_stream_stops_at_the_first_bad_offset() {
        let bytes = snapshot_of(b"");
        let ready = snapshot::ready_end(&bytes).unwrap();
        let mut a = Attachment::new();
        a.open(&welcome("inc"));
        a.collect(attached(0, 0, &bytes)).unwrap();
        a.collect(frame(FrameType::Snapshot, bytes[..ready].to_vec()))
            .unwrap();
        a.collect(frame(FrameType::SnapshotReady, vec![])).unwrap();
        a.collect(json(
            FrameType::Resized,
            &Resized {
                seq: 1,
                offset: 0,
                cols: 20,
                rows: 5,
            },
        ))
        .unwrap();
        for (offset, byte) in [(0, b'a'), (2, b'b'), (1, b'c')] {
            a.collect(frame(
                FrameType::Output,
                proto::encode_output(offset, &[byte]),
            ))
            .unwrap();
        }
        a.collect(frame(FrameType::Snapshot, bytes[ready..].to_vec()))
            .unwrap();
        let mut seen = Vec::new();
        let result = a.handle(
            frame(FrameType::SnapshotEnd, vec![]),
            &mut |action, _, _| seen.push(action),
        );
        assert!(matches!(result, Err(Error::Desync(_))));
        assert_eq!(
            seen,
            [
                Action::Resized { cols: 20, rows: 5 },
                Action::Output(vec![b'a'])
            ]
        );
        assert_eq!(text(a.term().unwrap()), "a");
    }

    #[test]
    fn exited_during_a_bootstrap_waits_for_snapshot_end() {
        let bytes = snapshot_of(b"one\r\ntwo\r\n");
        let ready = snapshot::ready_end(&bytes).unwrap();
        let mut a: Attachment = Attachment::new();
        a.open(&welcome("inc"));
        a.collect(attached(100, 0, &bytes)).unwrap();
        assert_eq!(
            a.collect(frame(FrameType::Snapshot, bytes[..ready].to_vec()))
                .unwrap(),
            vec![Action::Screen]
        );
        a.collect(frame(FrameType::SnapshotReady, vec![])).unwrap();
        let exited = Exited {
            seq: 1,
            offset: 100,
            exit: Exit::Code { code: 3 },
        };
        assert_eq!(a.collect(json(FrameType::Exited, &exited)).unwrap(), vec![]);
        assert!(!a.ended(), "held until the history has arrived");
        a.collect(frame(FrameType::Snapshot, bytes[ready..].to_vec()))
            .unwrap();
        assert_eq!(
            a.collect(frame(FrameType::SnapshotEnd, vec![])).unwrap(),
            vec![Action::Exited(Exit::Code { code: 3 })]
        );
        assert!(a.ended());
        assert!(a.collect(frame(FrameType::SnapshotEnd, vec![])).is_err());
        assert!(a.ended());
    }

    #[test]
    fn a_snapshot_cut_before_finish_is_a_protocol_error() {
        let bytes = snapshot_of(b"one\r\ntwo\r\n");
        let ready = snapshot::ready_end(&bytes).unwrap();
        let mut a: Attachment = Attachment::new();
        a.open(&welcome("inc"));
        a.collect(attached(0, 0, &bytes)).unwrap();
        a.collect(frame(FrameType::Snapshot, bytes[..ready].to_vec()))
            .unwrap();
        a.collect(frame(FrameType::SnapshotReady, vec![])).unwrap();
        a.collect(frame(
            FrameType::Snapshot,
            bytes[ready..bytes.len() - 1].to_vec(),
        ))
        .unwrap();
        assert!(matches!(
            a.collect(frame(FrameType::SnapshotEnd, vec![])),
            Err(Error::Protocol(m)) if m.contains("FINISH")
        ));
    }

    #[test]
    fn an_empty_snapshot_still_bootstraps_and_a_resume_needs_a_terminal() {
        let mut a: Attachment = Attachment::new();
        a.open(&welcome("inc"));
        a.collect(attached(0, 0, b"")).unwrap();
        assert!(matches!(a.state, State::Bootstrapping { .. }));
        let mut fresh: Attachment = Attachment::new();
        fresh.open(&welcome("inc"));
        let resumed = Attached {
            snapshot_bytes: None,
            ..attached(0, 0, b"").json().unwrap()
        };
        assert!(matches!(
            fresh.collect(json(FrameType::Attached, &resumed)),
            Err(Error::Protocol(m)) if m.contains("resume without a terminal")
        ));
    }

    #[test]
    fn the_cursor_keeps_the_incarnation_it_was_obtained_under() {
        let bytes = snapshot_of(b"");
        let mut a: Attachment = Attachment::new();
        a.open(&welcome("first"));
        a.collect(attached(7, 0, &bytes)).unwrap();
        a.collect(frame(FrameType::Snapshot, bytes.clone()))
            .unwrap();
        a.collect(frame(FrameType::SnapshotReady, vec![])).unwrap();
        a.collect(frame(FrameType::SnapshotEnd, vec![])).unwrap();
        assert_eq!(a.resume().unwrap().incarnation, "first");
        assert_eq!(a.open(&welcome("second")).unwrap().incarnation, "first");
        a.collect(attached(0, 0, &bytes)).unwrap();
        a.collect(frame(FrameType::Snapshot, bytes.clone()))
            .unwrap();
        a.collect(frame(FrameType::SnapshotReady, vec![])).unwrap();
        a.collect(frame(FrameType::SnapshotEnd, vec![])).unwrap();
        assert_eq!(a.resume().unwrap().incarnation, "second");
    }

    #[test]
    fn gap_discards_and_errors_classify() {
        let mut a: Attachment = Attachment::new();
        let gap = Gap { from: 1, to: 9 };
        assert_eq!(
            a.collect(json(FrameType::Gap, &gap)).unwrap(),
            vec![Action::Gap(gap)]
        );
        assert!(!a.ended());
        let soft = ErrorMessage {
            id: None,
            code: proto::ErrorCode::ReadOnly,
            message: String::new(),
        };
        assert_eq!(
            a.collect(json(FrameType::Error, &soft)).unwrap(),
            vec![Action::Refused(soft.clone())]
        );
        assert!(!a.ended());
        let hard = ErrorMessage {
            id: None,
            code: proto::ErrorCode::TooSlow,
            message: String::new(),
        };
        assert_eq!(
            a.collect(json(FrameType::Error, &hard)).unwrap(),
            vec![Action::Ended(hard.clone())]
        );
        assert!(a.ended());
    }
}

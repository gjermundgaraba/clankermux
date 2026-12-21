include!("read-pair.rs");

use serde_json::value::{RawValue, to_raw_value};
use std::cell::{Cell, RefCell};
use std::fs::{self, File};
use std::path::Path;

mod cache;
type Raw = Box<RawValue>;

#[derive(Debug, PartialEq, Eq)]
enum Call {
    Lookup(String),
    Get(ReadKey, u64, Option<String>),
    Decode(bool, FileStamp),
    Terminal(u64, Rows, ReadFormat, usize),
    Last(u64, Size),
    Replay(Vec<u8>, Size, ReadFormat, usize, usize),
    Encode(proto::Read),
    Insert(ReadKey, u64, String, usize),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Case {
    Normal,
    Gone,
    Cut,
    NoCommand,
    DecodeError,
    TermError,
    ReplayError,
    EncodeError,
}

thread_local! {
    static OBSERVED: RefCell<Option<Shared>> = const { RefCell::new(None) };
    static CASE: Cell<Case> = const { Cell::new(Case::Normal) };
    static CALLS: RefCell<Vec<Call>> = const { RefCell::new(Vec::new()) };
}

fn note(call: Call) {
    OBSERVED.with_borrow(|session| {
        if let Some(shared) = session {
            let held = match shared.try_lock() {
                Ok(_) => false,
                Err(std::sync::TryLockError::WouldBlock) => true,
                Err(err) => panic!("unexpected lock state {err}"),
            };
            let expected = match &call {
                Call::Get(key, _, _) => key.file.is_none(),
                Call::Last(..) | Call::Terminal(1, ..) => true,
                _ => false,
            };
            assert_eq!(held, expected, "{call:?}");
        }
    });
    CALLS.with_borrow_mut(|calls| calls.push(call));
}

struct Recent<K, V>(cache::Recent<K, V>);

impl Recent<ReadKey, Raw> {
    fn get(&self, key: &ReadKey, revision: u64) -> Option<Arc<Raw>> {
        let hit = self.0.get(key, revision);
        note(Call::Get(key.clone(), revision, hit.as_ref().map(|r| r.get().into())));
        hit
    }

    fn insert(&self, key: ReadKey, revision: u64, value: Raw, bytes: usize) -> Arc<Raw> {
        note(Call::Insert(key.clone(), revision, value.get().into(), bytes));
        self.0.insert(key, revision, value, bytes)
    }
}

impl Registry {
    fn get(&self, id: &str) -> Result<Shared, Fail> {
        note(Call::Lookup(id.into()));
        self.observed
            .clone()
            .filter(|_| id == self.id)
            .ok_or_else(|| (ErrorCode::NoSuchSession, format!("no session {id}")))
    }
}

mod serde_json {
    pub mod value {
        use super::super::{CASE, Call, Case, Raw, note};

        #[cfg(native_raw)]
        pub use ::serde_json::value::RawValue;

        #[cfg(not(native_raw))]
        pub struct RawValue(String);

        #[cfg(not(native_raw))]
        impl RawValue {
            pub fn get(&self) -> &str {
                &self.0
            }
        }

        pub fn to_raw_value(read: &proto::Read) -> Result<Raw, String> {
            note(Call::Encode(read.clone()));
            if CASE.get() == Case::EncodeError {
                return Err("encode".into());
            }
            let text = ::serde_json::to_string(read).map_err(|e| e.to_string())?;
            #[cfg(native_raw)]
            {
                let encoded = ::serde_json::value::to_raw_value(read).map_err(|e| e.to_string())?;
                assert_eq!(encoded.get(), text);
                Ok(encoded)
            }
            #[cfg(not(native_raw))]
            Ok(Box::new(RawValue(text)))
        }
    }
}

fn term(token: u64) -> Term {
    Term { token, columns: 81, lines: 24, pos: CursorPosition { col: 7, row: 3 } }
}

mod snapshot {
    use super::*;

    fn open(file: File, screen: bool) -> Result<Term, String> {
        note(Call::Decode(screen, FileStamp::of(&file).unwrap()));
        if CASE.get() == Case::DecodeError {
            return Err("decode".into());
        }
        Ok(term(if screen { 2 } else { 3 }))
    }

    pub fn decode_screen(file: File) -> Result<Term, String> {
        open(file, true)
    }
    pub fn decode(file: File) -> Result<Term, String> {
        open(file, false)
    }
}

fn rendered(token: u64) -> Text {
    Text { text: format!("Ω\n\"{token}\\\u{0}"), truncated: CASE.get() == Case::Cut }
}

fn from_terminal(t: &Term, rows: Rows, format: ReadFormat, budget: usize) -> Result<Text, Fail> {
    note(Call::Terminal(t.token, rows, format, budget));
    if CASE.get() == Case::TermError {
        return Err((ErrorCode::ScopeUnavailable, "terminal".into()));
    }
    Ok(rendered(t.token))
}

const BYTES: &[u8] = b"\x1b[32m\x00\xff";

fn last_command_bytes(s: &Session) -> Result<(Vec<u8>, bool), Fail> {
    note(Call::Last(s.revision, s.size()));
    if CASE.get() == Case::NoCommand {
        return Err((ErrorCode::ScopeUnavailable, "command".into()));
    }
    if s.live().is_none() {
        return Ok((Vec::new(), true));
    }
    Ok((BYTES.to_vec(), CASE.get() == Case::Gone))
}

fn replay(
    bytes: &[u8],
    size: Size,
    format: ReadFormat,
    limit: usize,
    budget: usize,
) -> Result<Text, Fail> {
    note(Call::Replay(bytes.to_vec(), size, format, limit, budget));
    if CASE.get() == Case::ReplayError {
        return Err(internal("replay"));
    }
    Ok(rendered(4))
}

fn registry(path: Option<&Path>) -> Registry {
    let body = match path {
        Some(path) => Body::Parked(Parked {
            snapshot_path: path.to_owned(),
            cols: 119,
            rows: 31,
            offset: 87,
            marker: 4,
        }),
        None => {
            Body::Live(Box::new(Live { term: term(1), stream: Stream { bytes: 53, sequence: 2 } }))
        }
    };
    Registry {
        id: "id".into(),
        observed: Some(Arc::new(Mutex::new(Session { body, exited_at: None, revision: 29 }))),
        config: Config { limits: Limits { max_frame: 4273, scrollback: 311, ..Limits::default() } },
        reads: Recent(cache::Recent::new()),
    }
}

#[cfg(native_raw)]
struct Writer {
    max_frame: usize,
    attempts: RefCell<Vec<Vec<u8>>>,
}

#[cfg(native_raw)]
impl Writer {
    fn send(&self, frame: Vec<u8>) -> bool {
        self.attempts.borrow_mut().push(frame);
        false
    }
}

#[cfg(native_raw)]
fn replies(raw: &Arc<Raw>) {
    let read: proto::Read = ::serde_json::from_str(raw.get()).unwrap();
    for id in [i64::MIN, 0, i64::MAX] {
        let payload = ::serde_json::to_vec(&proto::Reply { id, result: &read }).unwrap();
        if id == i64::MIN {
            assert_eq!(payload.len(), raw.get().len() + 37);
        }
        let error = |message: &str| {
            ::serde_json::to_vec(&proto::ErrorMessage {
                id: Some(id),
                code: ErrorCode::LimitExceeded,
                message: message.into(),
            })
            .unwrap()
        };
        for max_frame in [0, payload.len() - 1, payload.len(), payload.len() + 1] {
            let writer = Writer { max_frame, attempts: RefCell::default() };
            writer.reply(id, raw.as_ref());
            writer.reply_raw(id, raw.as_ref());
            let expected = if payload.len() <= max_frame {
                proto::encode_frame(FrameType::Reply, 0, &payload)
            } else {
                let mut body = error("reply exceeds max_frame");
                if body.len() > max_frame {
                    body = error("error details exceed max_frame");
                }
                proto::encode_frame(FrameType::Error, 0, &body)
            };
            assert_eq!(writer.attempts.into_inner(), [expected.clone(), expected]);
        }
    }
}

fn observe(
    registry: &Registry,
    p: ReadParams,
    case: Case,
    original: bool,
) -> (Vec<Call>, Result<String, Fail>) {
    OBSERVED.set(registry.observed.clone());
    CASE.set(case);
    let result = if original {
        original::read(registry, p)
    } else {
        lifted::read(registry, p, last_command_bytes, from_terminal, replay, to_raw_value)
    };
    OBSERVED.set(None);
    #[cfg(native_raw)]
    if original && let Ok(raw) = &result {
        replies(raw);
    }
    (CALLS.take(), result.map(|r| r.get().to_owned()))
}

type Pair = [Registry; 2];

fn pair(path: Option<&Path>) -> Pair {
    [registry(path), registry(path)]
}

fn compare(pair: &Pair, p: &ReadParams, case: Case, route: &str) -> Result<proto::Read, Fail> {
    let reference = observe(&pair[0], p.clone(), case, true);
    let got = observe(&pair[1], p.clone(), case, false);
    assert_eq!(reference, got, "{p:?} {case:?}");
    let (calls, result) = reference;
    println!("{result:?}");
    let path: Vec<_> = calls
        .iter()
        .map(|call| match call {
            Call::Lookup(id) => {
                assert_eq!(id, &p.session);
                "lookup"
            }
            Call::Get(_, _, None) => "miss",
            Call::Get(_, _, Some(raw)) => {
                assert_eq!(result.as_ref(), Ok(raw));
                "hit"
            }
            Call::Decode(true, _) => "screen",
            Call::Decode(false, _) => "full",
            Call::Terminal(..) => "term",
            Call::Last(..) => "last",
            Call::Replay(..) => "replay",
            Call::Encode(..) => "encode",
            Call::Insert(_, _, raw, bytes) => {
                assert_eq!(result.as_ref(), Ok(raw));
                assert_eq!(*bytes, raw.len());
                "insert"
            }
        })
        .collect();
    assert_eq!(path.join(" "), route, "{p:?} {case:?}");
    if calls.len() > 1 {
        let r = &pair[0];
        let s = r.observed.as_ref().unwrap().lock().unwrap();
        let rows = Rows::of(p).unwrap();
        let format = p.format.unwrap_or_default();
        let file = match &s.body {
            Body::Parked(parked) if rows != Rows::LastCommand => {
                Some(FileStamp::of(&File::open(&parked.snapshot_path).unwrap()).unwrap())
            }
            _ => None,
        };
        let key = ReadKey { session: p.session.clone(), rows, format, file };
        let budget = proto::cap(r.config.limits.max_frame).saturating_sub(4096);
        for call in &calls {
            match call {
                Call::Get(k, v, _) | Call::Insert(k, v, _, _) => {
                    assert_eq!((k, *v), (&key, s.revision))
                }
                Call::Decode(_, stamp) => assert_eq!(Some(stamp), key.file.as_ref()),
                Call::Terminal(token, scope, f, n) => {
                    let expected = if s.live().is_some() {
                        1
                    } else if route.contains("screen") {
                        2
                    } else {
                        3
                    };
                    assert_eq!((*token, *scope, *f, *n), (expected, rows, format, budget));
                }
                Call::Last(v, size) => assert_eq!((*v, *size), (s.revision, s.size())),
                Call::Replay(data, size, f, limit, n) => {
                    let bytes = if s.live().is_some() { BYTES } else { &[] };
                    assert_eq!(
                        (data.as_slice(), *size, *f, *limit, *n),
                        (bytes, s.size(), format, 311, budget)
                    );
                }
                Call::Encode(read) => {
                    let cursor = s.live().map(|_| proto::Cursor { x: 7, y: 3 });
                    assert_eq!(
                        (read.cols, read.rows, read.offset, read.status, read.cursor.as_ref()),
                        (
                            s.size().cols,
                            s.size().rows,
                            s.cursor().offset,
                            s.status(),
                            cursor.as_ref()
                        )
                    );
                    if let Ok(raw) = &result {
                        assert_eq!(raw, &::serde_json::to_string(read).unwrap());
                    }
                }
                _ => (),
            }
        }
    }
    result.map(|raw| ::serde_json::from_str(&raw).unwrap())
}

fn exercise(snapshot: &Path) {
    use Case::*;
    use ErrorCode::{Internal, InvalidRequest, NoSuchSession, ScopeUnavailable};
    use ReadScope::*;
    let default = ReadParams { session: "id".into(), scope: None, scrollback: None, format: None };
    let last = ReadParams { scope: Some(LastCommand), ..default.clone() };
    let mut absent = pair(None);
    for r in &mut absent {
        r.observed = None;
    }
    let invalid = ReadParams { scrollback: Some(0), ..last.clone() };
    assert_eq!(compare(&absent, &invalid, Normal, "").unwrap_err().0, InvalidRequest);
    assert_eq!(compare(&absent, &default, Normal, "lookup").unwrap_err().0, NoSuchSession);
    let wrong = ReadParams { session: "missing".into(), ..default.clone() };
    assert_eq!(compare(&pair(None), &wrong, Normal, "lookup").unwrap_err().0, NoSuchSession);

    let parked = Some(snapshot);
    fs::write(snapshot, b"snapshot").unwrap();
    for path in [None, parked] {
        for (scope, scrollback) in [
            (None, None),
            (Some(Screen), Some(0)),
            (Some(Screen), Some(u32::MAX)),
            (Some(History), None),
            (Some(Alternate), None),
            (Some(LastCommand), None),
        ] {
            for format in
                [None, Some(ReadFormat::Text), Some(ReadFormat::Vt), Some(ReadFormat::Html)]
            {
                let p = ReadParams { scope, scrollback, format, ..default.clone() };
                let mut states = pair(path);
                let route = match (path, scope, scrollback) {
                    (_, Some(LastCommand), _) => "lookup miss last replay encode insert",
                    (None, _, _) => "lookup miss term encode insert",
                    (Some(_), Some(History), _) | (Some(_), _, Some(1..)) => {
                        "lookup miss full term encode insert"
                    }
                    _ => "lookup miss screen term encode insert",
                };
                let first = compare(&states, &p, Normal, route).unwrap();
                assert_eq!(first.truncated, path.is_some() && scope == Some(LastCommand));
                let hit = compare(&states, &p, DecodeError, "lookup hit").unwrap();
                assert_eq!(hit, first);
                for r in &mut states {
                    r.config.limits.max_frame = 2;
                    let mut s = r.observed.as_ref().unwrap().lock().unwrap();
                    s.exited_at = Some("done".into());
                    s.revision += 1;
                }
                let stale = compare(&states, &p, Cut, route).unwrap();
                assert_eq!(stale.status, Status::Exited);
                assert!(stale.truncated);
                assert_eq!(compare(&states, &p, TermError, "lookup hit").unwrap(), stale);
            }
        }
    }

    let live = pair(None);
    let html = ReadParams { format: Some(ReadFormat::Html), ..default.clone() };
    let history = ReadParams { scope: Some(History), ..default.clone() };
    for p in [&default, &html, &history] {
        compare(&live, p, Normal, "lookup miss term encode insert").unwrap();
    }
    compare(&live, &default, TermError, "lookup hit").unwrap();
    let read = compare(&live, &last, Gone, "lookup miss last replay encode insert").unwrap();
    assert!(read.truncated);
    let disk = pair(parked);
    assert_eq!(
        compare(&disk, &history, TermError, "lookup miss full term").unwrap_err().0,
        ScopeUnavailable
    );
    let route = "lookup miss screen term encode insert";
    compare(&disk, &default, Normal, route).unwrap();
    fs::write(snapshot, b"longer snapshot").unwrap();
    assert_eq!(
        compare(&disk, &default, DecodeError, "lookup miss screen").unwrap_err().0,
        Internal
    );
    compare(&disk, &default, Normal, route).unwrap();
    let replacement = snapshot.with_extension("replacement");
    fs::write(&replacement, b"longer snapshot").unwrap();
    fs::rename(replacement, snapshot).unwrap();
    compare(&disk, &default, Cut, route).unwrap();
    fs::remove_file(snapshot).unwrap();
    assert_eq!(compare(&disk, &default, Normal, "lookup").unwrap_err().0, Internal);
    compare(&disk, &last, Normal, "lookup miss last replay encode insert").unwrap();

    for (p, case, route, code) in [
        (&last, NoCommand, "lookup miss last", ScopeUnavailable),
        (&last, ReplayError, "lookup miss last replay", Internal),
        (&default, TermError, "lookup miss term", ScopeUnavailable),
        (&default, EncodeError, "lookup miss term encode", Internal),
    ] {
        assert_eq!(compare(&pair(None), p, case, route).unwrap_err().0, code);
    }
}

fn main() {
    let dir = PathBuf::from(std::env::args_os().nth(1).expect("fresh snapshot directory"));
    fs::create_dir(&dir).unwrap();
    exercise(&dir.join("snapshot"));
    fs::remove_dir(dir).unwrap();
}

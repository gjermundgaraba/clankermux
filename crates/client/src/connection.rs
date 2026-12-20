use std::collections::HashMap;
use std::fmt;
use std::io;
use std::sync::atomic::{AtomicI64, Ordering};
use std::sync::{Arc, Mutex};

use proto::{
    ClientPeer, ErrorMessage, FrameDecoder, FrameType, Header, Hello, Limits, Numbered, Open,
    Welcome, encode_frame, encode_json_frame,
};
use serde::Serialize;
use serde::de::DeserializeOwned;
use serde_json::Value;
use tokio::io::{AsyncRead, AsyncReadExt, AsyncWrite, AsyncWriteExt};
use tokio::net::UnixStream;
use tokio::sync::{oneshot, watch};

pub use crate::queue::Receiver;
use crate::queue::{self, SendError, Sender, WeakSender};

const ATTACHMENT_QUEUE_BYTES: usize = 4 * 1024 * 1024;
const EVENT_QUEUE_BYTES: usize = 1024 * 1024;
const OUTGOING_QUEUE_BYTES: usize = 4 * 1024 * 1024;

#[derive(Debug, Clone)]
pub enum Error {
    Io(Arc<io::Error>),
    Protocol(String),
    Desync(String),
    Server(ErrorMessage),
    Closed,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Io(e) => write!(f, "{e}"),
            Error::Protocol(m) => write!(f, "protocol error: {m}"),
            Error::Desync(m) => write!(f, "out of sync: {m}"),
            Error::Server(e) => write!(f, "{}: {}", e.code, e.message),
            Error::Closed => write!(f, "connection closed"),
        }
    }
}

impl std::error::Error for Error {}

impl From<io::Error> for Error {
    fn from(e: io::Error) -> Self {
        Error::Io(Arc::new(e))
    }
}

impl From<ErrorMessage> for Error {
    fn from(e: ErrorMessage) -> Self {
        Error::Server(e)
    }
}

#[derive(Debug)]
pub struct Frame {
    pub header: Header,
    pub payload: Vec<u8>,
}

impl Frame {
    pub fn new(frame_type: FrameType, channel: u32, payload: Vec<u8>) -> Frame {
        let length = u32::try_from(payload.len()).expect("frame payload longer than u32");
        Frame {
            header: Header {
                frame_type,
                channel,
                length,
            },
            payload,
        }
    }

    pub fn json<T: DeserializeOwned>(&self) -> Result<T, Error> {
        serde_json::from_slice(&self.payload)
            .map_err(|e| Error::Protocol(format!("{:?} payload: {e}", self.header.frame_type)))
    }
}

enum Channel {
    Open(Sender<Frame>),
    Closing,
}

struct Routes {
    pending: HashMap<i64, oneshot::Sender<Result<Value, ErrorMessage>>>,
    channels: HashMap<u32, Channel>,
    events: Option<Sender<Numbered>>,
    ended: watch::Sender<Option<Error>>,
}

pub struct Reply {
    id: i64,
    rx: oneshot::Receiver<Result<Value, ErrorMessage>>,
}

impl Reply {
    pub fn id(&self) -> i64 {
        self.id
    }
}

pub struct Connection {
    tx: Sender<Vec<u8>>,
    pub welcome: Welcome,
    next_id: AtomicI64,
    routes: Arc<Mutex<Routes>>,
}

pub fn hello(name: &str, engine: Option<&str>) -> Hello {
    Hello {
        version: proto::VERSION,
        client: ClientPeer {
            name: name.into(),
            version: env!("CARGO_PKG_VERSION").into(),
        },
        engine: engine.map(str::to_string),
        capabilities: Vec::new(),
    }
}

impl Connection {
    pub async fn connect_unix(path: &std::path::Path, hello: Hello) -> Result<Self, Error> {
        let stream = UnixStream::connect(path).await?;
        Self::handshake(stream, hello).await
    }

    pub async fn handshake<S: AsyncRead + AsyncWrite + Send + 'static>(
        stream: S,
        hello: Hello,
    ) -> Result<Self, Error> {
        let (mut reader, mut writer) = tokio::io::split(stream);
        writer
            .write_all(&encode_json_frame(FrameType::Hello, 0, &hello))
            .await?;
        writer.flush().await?;
        let mut decoder = FrameDecoder::default();
        let mut buf = vec![0u8; 64 * 1024];
        let welcome = loop {
            if let Some((header, payload)) = decoder
                .next_frame(Limits::default().max_frame)
                .map_err(|e| Error::Protocol(e.to_string()))?
            {
                let frame = Frame { header, payload };
                match header.frame_type {
                    FrameType::Welcome => break frame.json::<Welcome>()?,
                    FrameType::Error => return Err(frame.json::<ErrorMessage>()?.into()),
                    other => return Err(Error::Protocol(format!("{other:?} before WELCOME"))),
                }
            }
            match reader.read(&mut buf).await? {
                0 => return Err(Error::Closed),
                n => decoder.push(&buf[..n]),
            }
        };
        let (tx, rx) = queue::channel(OUTGOING_QUEUE_BYTES);
        let (ended, stopped) = watch::channel(None);
        let routes = Arc::new(Mutex::new(Routes {
            pending: HashMap::new(),
            channels: HashMap::new(),
            events: None,
            ended,
        }));
        let max_frame = welcome.limits.max_frame;
        tokio::spawn(write_loop(writer, rx, routes.clone(), stopped.clone()));
        tokio::spawn(read_loop(
            reader,
            decoder,
            max_frame,
            routes.clone(),
            tx.downgrade(),
            stopped,
        ));
        Ok(Connection {
            tx,
            welcome,
            next_id: AtomicI64::new(1),
            routes,
        })
    }

    pub fn send(&self, frame_type: FrameType, channel: u32, payload: &[u8]) -> Result<(), Error> {
        if frame_type == FrameType::Request {
            let limits = &self.welcome.limits;
            let limit = limits
                .control_body
                .min(limits.max_frame)
                .min(u64::from(u32::MAX));
            if payload.len() > proto::cap(limit) {
                return Err(self.ended().unwrap_or_else(|| {
                    Error::Protocol(format!(
                        "request is {} bytes; limit is {limit} bytes",
                        payload.len()
                    ))
                }));
            }
        }
        self.send_frame(encode_frame(frame_type, channel, payload))
    }

    fn send_frame(&self, frame: Vec<u8>) -> Result<(), Error> {
        if let Some(error) = self.ended() {
            return Err(error);
        }
        let len = frame.len();
        match self.tx.send(frame, len) {
            Ok(()) => Ok(()),
            Err(SendError::Full(_)) => {
                end_routes(
                    &self.routes,
                    Error::Desync("outgoing queue full; reconnect with fresh OPENs".into()),
                );
                Err(self.ended().expect("just ended"))
            }
            Err(SendError::Closed) => Err(self.ended().unwrap_or(Error::Closed)),
        }
    }

    pub fn send_json<T: Serialize>(
        &self,
        frame_type: FrameType,
        channel: u32,
        body: &T,
    ) -> Result<(), Error> {
        if frame_type == FrameType::Request {
            let payload = serde_json::to_vec(body)
                .map_err(|e| Error::Protocol(format!("cannot encode request: {e}")))?;
            return self.send(frame_type, channel, &payload);
        }
        self.send_frame(encode_json_frame(frame_type, channel, body))
    }

    pub async fn request<T: Serialize>(&self, method: &str, params: T) -> Result<Value, Error> {
        let reply = self.begin(method, params)?;
        self.finish(reply).await
    }

    pub fn begin<T: Serialize>(&self, method: &str, params: T) -> Result<Reply, Error> {
        let id = self.next_id.fetch_add(1, Ordering::Relaxed);
        let (reply_tx, reply_rx) = oneshot::channel();
        {
            let mut routes = self.routes.lock().unwrap();
            if let Some(ended) = routes.ended.borrow().clone() {
                return Err(ended);
            }
            routes.pending.insert(id, reply_tx);
        }
        if let Err(error) = self.send_json(
            FrameType::Request,
            0,
            &proto::Request {
                id,
                method: method.into(),
                params,
            },
        ) {
            self.routes.lock().unwrap().pending.remove(&id);
            return Err(error);
        }
        Ok(Reply { id, rx: reply_rx })
    }

    pub async fn finish(&self, reply: Reply) -> Result<Value, Error> {
        match reply.rx.await {
            Ok(Ok(value)) => Ok(value),
            Ok(Err(error)) => Err(error.into()),
            Err(_) => Err(self.ended().unwrap_or(Error::Closed)),
        }
    }

    pub async fn call<T: Serialize, R: DeserializeOwned>(
        &self,
        method: &str,
        params: T,
    ) -> Result<R, Error> {
        let value = self.request(method, params).await?;
        serde_json::from_value(value).map_err(|e| Error::Protocol(format!("{method} reply: {e}")))
    }

    pub fn open(&self, channel: u32, open: &Open) -> Result<Receiver<Frame>, Error> {
        let (tx, rx) = queue::channel(ATTACHMENT_QUEUE_BYTES);
        {
            let mut routes = self.routes.lock().unwrap();
            if let Some(ended) = routes.ended.borrow().clone() {
                return Err(ended);
            }
            if routes.channels.contains_key(&channel) {
                return Err(Error::Protocol("attachment channel is still open".into()));
            }
            routes.channels.insert(channel, Channel::Open(tx));
        }
        self.send_json(FrameType::Open, channel, open)?;
        Ok(rx)
    }

    pub fn events(&self) -> Receiver<Numbered> {
        let (tx, rx) = queue::channel(EVENT_QUEUE_BYTES);
        let mut routes = self.routes.lock().unwrap();
        if routes.ended.borrow().is_none() {
            routes.events = Some(tx);
        }
        rx
    }

    pub fn ended(&self) -> Option<Error> {
        self.routes.lock().unwrap().ended.borrow().clone()
    }
}

async fn read_loop<R: AsyncRead + Unpin>(
    mut reader: R,
    mut decoder: FrameDecoder,
    max_frame: u64,
    routes: Arc<Mutex<Routes>>,
    outgoing: WeakSender<Vec<u8>>,
    mut stopped: watch::Receiver<Option<Error>>,
) {
    let mut buf = vec![0u8; 64 * 1024];
    let reason = loop {
        if stopped.borrow().is_some() {
            return;
        }
        match decoder.next_frame(max_frame) {
            Ok(Some((header, payload))) => {
                if let Err(reason) = route(&routes, &outgoing, Frame { header, payload }) {
                    break reason;
                }
                continue;
            }
            Ok(None) => {}
            Err(err) => break Error::Protocol(err.to_string()),
        }
        let read = tokio::select! {
            biased;
            _ = stopped.changed() => return,
            read = reader.read(&mut buf) => read,
        };
        match read {
            Ok(0) => break Error::Closed,
            Ok(n) => decoder.push(&buf[..n]),
            Err(err) => break err.into(),
        }
    };
    end_routes(&routes, reason);
}

async fn write_loop<W: AsyncWrite + Unpin>(
    mut writer: W,
    mut rx: Receiver<Vec<u8>>,
    routes: Arc<Mutex<Routes>>,
    mut stopped: watch::Receiver<Option<Error>>,
) {
    let reason = loop {
        let next = tokio::select! {
            biased;
            _ = stopped.changed() => return,
            next = rx.rx.recv() => next,
        };
        let Some(bytes) = next else {
            break Error::Closed;
        };
        let result = tokio::select! {
            biased;
            _ = stopped.changed() => return,
            result = async {
                writer.write_all(&bytes.value).await?;
                writer.flush().await
            } => result,
        };
        if let Err(err) = result {
            break err.into();
        }
    };
    end_routes(&routes, reason);
    let _ = writer.shutdown().await;
}

fn loss_frame(channel: u32, message: &str) -> Frame {
    let payload = serde_json::to_vec(&ErrorMessage {
        id: None,
        code: proto::ErrorCode::TooSlow,
        message: message.into(),
    })
    .expect("serializable");
    Frame::new(FrameType::Error, channel, payload)
}

fn detached(payload: &[u8]) -> Option<proto::Closed> {
    #[derive(serde::Deserialize)]
    struct Ending {
        reason: String,
        #[serde(default, deserialize_with = "message")]
        message: Option<String>,
    }

    fn message<'de, D: serde::Deserializer<'de>>(de: D) -> Result<Option<String>, D::Error> {
        serde::Deserialize::deserialize(de).map(Some)
    }

    std::str::from_utf8(payload).ok()?;
    let ending: Ending = proto::decode_object(payload).ok()?;
    (ending.reason == "detached").then_some(proto::Closed {
        reason: proto::ClosedReason::Detached,
        message: ending.message,
    })
}

fn overflow_frame(frame: &Frame) -> Frame {
    let channel = frame.header.channel;
    let loss = loss_frame(channel, "attachment queue full; fresh OPEN required");
    if frame.header.frame_type != FrameType::Closed {
        return loss;
    }
    let Some(mut closed) = detached(&frame.payload) else {
        return loss;
    };
    let mut payload = loss.payload;
    let limit = payload.len();
    let mut remaining = payload.as_mut_slice();
    if serde_json::to_writer(&mut remaining, &closed).is_err() {
        closed.message = None;
        remaining = payload.as_mut_slice();
        serde_json::to_writer(&mut remaining, &closed).expect("detached fits in the loss frame");
    }
    let length = limit - remaining.len();
    payload.truncate(length);
    Frame::new(FrameType::Closed, channel, payload)
}

fn end_routes(routes: &Mutex<Routes>, reason: Error) {
    let mut routes = routes.lock().unwrap();
    if routes.ended.borrow().is_some() {
        return;
    }
    for (channel, state) in routes.channels.drain() {
        if let (Channel::Open(tx), Error::Desync(message)) = (state, &reason) {
            tx.end(loss_frame(channel, message));
        }
    }
    routes.pending.clear();
    routes.events = None;
    routes.ended.send_replace(Some(reason));
}

fn route(
    routes: &Mutex<Routes>,
    outgoing: &WeakSender<Vec<u8>>,
    frame: Frame,
) -> Result<(), Error> {
    let mut routes = routes.lock().unwrap();
    let channel = frame.header.channel;
    if routes.ended.borrow().is_some() {
        return Ok(());
    }
    if channel != 0 {
        let Some(state) = routes.channels.get(&channel) else {
            return Ok(());
        };
        let terminal = frame.header.frame_type == FrameType::Closed
            || (frame.header.frame_type == FrameType::Error
                && !crate::attachment::keeps_attachment(frame.json::<ErrorMessage>()?.code));
        if let Channel::Open(tx) = state {
            let bytes = proto::HEADER_LEN + frame.payload.len();
            if let Err(error) = tx.send(frame, bytes) {
                if let Some(Channel::Open(tx)) = routes.channels.insert(channel, Channel::Closing)
                    && let SendError::Full(rejected) = error
                {
                    tx.end(overflow_frame(&rejected));
                }
                if !terminal {
                    let close = encode_frame(FrameType::Close, channel, &[]);
                    outgoing.send(close, proto::HEADER_LEN).map_err(|_| {
                        Error::Desync(
                            "cannot queue CLOSE after local loss; reconnect with fresh OPENs"
                                .into(),
                        )
                    })?;
                }
            }
        }
        if terminal {
            routes.channels.remove(&channel);
        }
        return Ok(());
    }
    match frame.header.frame_type {
        FrameType::Reply => {
            let reply: proto::Reply = frame.json()?;
            if let Some(tx) = routes.pending.remove(&reply.id) {
                let _ = tx.send(Ok(reply.result));
            }
        }
        FrameType::Error => {
            let error: ErrorMessage = frame.json()?;
            match error.id {
                Some(id) => {
                    if let Some(tx) = routes.pending.remove(&id) {
                        let _ = tx.send(Err(error));
                    }
                }
                None => return Err(Error::Server(error)),
            }
        }
        FrameType::Event => {
            let event: Numbered = frame.json()?;
            if let Some(tx) = &routes.events {
                match tx.send(event, proto::HEADER_LEN + frame.payload.len()) {
                    Ok(()) => {}
                    Err(SendError::Closed) => routes.events = None,
                    Err(SendError::Full(_)) => {
                        return Err(Error::Desync(
                            "event queue full; reconnect and resubscribe, with fresh OPENs".into(),
                        ));
                    }
                }
            }
        }
        other => return Err(Error::Protocol(format!("{other:?} on channel 0"))),
    }
    Ok(())
}

#[derive(Debug, Clone)]
pub enum Endpoint {
    Unix(std::path::PathBuf),
    Tcp(String),
    Ssh(String),
}

impl Endpoint {
    pub async fn connect(&self, hello: Hello) -> Result<Connection, Error> {
        match self {
            Endpoint::Unix(path) => Connection::connect_unix(path, hello).await,
            Endpoint::Tcp(addr) => {
                let stream = tokio::net::TcpStream::connect(addr.as_str()).await?;
                let _ = stream.set_nodelay(true);
                Connection::handshake(stream, hello).await
            }
            Endpoint::Ssh(destination) => {
                let mut child = tokio::process::Command::new("ssh")
                    .arg(destination)
                    .args(["clankermux", "--stdio"])
                    .stdin(std::process::Stdio::piped())
                    .stdout(std::process::Stdio::piped())
                    .stderr(std::process::Stdio::piped())
                    .spawn()?;
                let stdin = child.stdin.take().expect("piped");
                let stdout = child.stdout.take().expect("piped");
                let mut stderr = child.stderr.take().expect("piped");
                let drain = tokio::spawn(async move {
                    const KEPT: usize = 4096;
                    let mut tail = Vec::new();
                    let mut buf = [0u8; 1024];
                    while let Ok(n @ 1..) = stderr.read(&mut buf).await {
                        tail.extend_from_slice(&buf[..n]);
                        if tail.len() > KEPT {
                            tail.drain(..tail.len() - KEPT);
                        }
                    }
                    String::from_utf8_lossy(&tail).into_owned()
                });
                match Connection::handshake(tokio::io::join(stdout, stdin), hello).await {
                    Ok(connection) => Ok(connection),
                    Err(error) => {
                        drop(child);
                        if !matches!(error, Error::Io(_) | Error::Closed) {
                            return Err(error);
                        }
                        let said = tokio::time::timeout(std::time::Duration::from_secs(2), drain)
                            .await
                            .ok()
                            .and_then(Result::ok)
                            .unwrap_or_default();
                        match said.trim() {
                            "" => Err(error),
                            said => Err(io::Error::other(format!("{error}; ssh: {said}")).into()),
                        }
                    }
                }
            }
        }
    }
}

impl fmt::Display for Endpoint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Endpoint::Unix(path) => write!(f, "{}", path.display()),
            Endpoint::Tcp(addr) => write!(f, "{addr}"),
            Endpoint::Ssh(destination) => write!(f, "ssh {destination}"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;

    fn routes() -> Mutex<Routes> {
        let (ended, _) = watch::channel(None);
        Mutex::new(Routes {
            pending: HashMap::new(),
            channels: HashMap::new(),
            events: None,
            ended,
        })
    }

    #[test]
    fn detached_reaches_a_full_attachment_after_its_output() {
        let routes = routes();
        let (outgoing, writes) = queue::channel(1024);
        let out = outgoing.downgrade();
        let output = proto::encode_output(0, b"x");
        let charge = size_of::<queue::Queued<Frame>>() + proto::HEADER_LEN + output.len();
        let deliver = |payload: Vec<u8>| {
            let (tx, mut rx) = queue::channel(charge);
            let old = routes.lock().unwrap().channels.insert(1, Channel::Open(tx));
            assert!(old.is_none());
            route(
                &routes,
                &out,
                Frame::new(FrameType::Output, 1, output.clone()),
            )
            .unwrap();
            route(&routes, &out, Frame::new(FrameType::Closed, 1, payload)).unwrap();
            assert_eq!(rx.try_recv().unwrap().payload, output);
            let last = rx.try_recv().unwrap();
            assert_eq!(last.header.channel, 1);
            assert_eq!(last.header.length as usize, last.payload.len());
            assert!(matches!(
                rx.try_recv(),
                Err(tokio::sync::mpsc::error::TryRecvError::Disconnected)
            ));
            assert!(writes.is_empty());
            last
        };

        let bare = deliver(br#"{"reason":"detached"}"#.to_vec());
        assert_eq!(bare.header.frame_type, FrameType::Closed);
        assert_eq!(
            bare.json::<proto::Closed>().unwrap().reason,
            proto::ClosedReason::Detached
        );

        let exact = "\"".repeat(20);
        let detached = |message: &str| {
            serde_json::to_vec(&serde_json::json!({
                "reason":"detached", "message":message, "extra":true
            }))
            .unwrap()
        };
        let kept = deliver(detached(&exact));
        assert_eq!(kept.header.frame_type, FrameType::Closed);
        let closed = kept.json::<proto::Closed>().unwrap();
        assert_eq!(closed.reason, proto::ClosedReason::Detached);
        assert_eq!(closed.message.as_deref(), Some(exact.as_str()));

        let over = deliver(detached(&(exact + "x")));
        assert_eq!(over.header.frame_type, FrameType::Closed);
        let closed = over.json::<proto::Closed>().unwrap();
        assert_eq!(closed.reason, proto::ClosedReason::Detached);
        assert_eq!(closed.message, None);

        for other in [
            br#"{"reason":"removed","message":"detached"}"#.as_slice(),
            br#"{"reason":"detached","message":5}"#,
            br#"{"reason":"detached","message":null}"#,
            br#"{"reason":{"detached":null}}"#,
            br#"["detached"]"#,
            b"{\"reason\":\"detached\",\"extra\":\"\xff\"}",
        ] {
            let loss = deliver(other.to_vec());
            assert_eq!(loss.header.frame_type, FrameType::Error);
            assert_eq!(
                loss.json::<ErrorMessage>().unwrap().code,
                proto::ErrorCode::TooSlow
            );
            assert_eq!(loss.payload.len(), kept.payload.len());
        }
    }

    #[tokio::test]
    async fn attachment_overflow_signals_loss_without_blocking_other_routes() {
        let routes = routes();
        let (outgoing, mut writes) = queue::channel(1024);
        let out = outgoing.downgrade();
        let charge = size_of::<queue::Queued<Frame>>() + proto::HEADER_LEN + 9;
        let (slow, mut slow_rx) = queue::channel(charge);
        let (fast, mut fast_rx) = queue::channel(1024);
        let (reply, mut reply_rx) = oneshot::channel();
        {
            let mut r = routes.lock().unwrap();
            r.channels.insert(1, Channel::Open(slow));
            r.channels.insert(2, Channel::Open(fast));
            r.pending.insert(7, reply);
        }
        for offset in 0..3 {
            route(
                &routes,
                &out,
                Frame::new(FrameType::Output, 1, proto::encode_output(offset, b"x")),
            )
            .unwrap();
        }
        assert_eq!(
            slow_rx.recv().await.unwrap().header.frame_type,
            FrameType::Output
        );
        let loss = slow_rx
            .recv()
            .await
            .unwrap()
            .json::<ErrorMessage>()
            .unwrap();
        assert_eq!(loss.code, proto::ErrorCode::TooSlow);
        assert!(slow_rx.recv().await.is_none());
        let close = writes.try_recv().unwrap();
        assert_eq!(
            proto::parse_frame(&close, 1024).unwrap().0.frame_type,
            FrameType::Close
        );
        assert!(writes.is_empty(), "only one CLOSE for the lost stream");
        assert!(matches!(
            routes.lock().unwrap().channels.get(&1),
            Some(Channel::Closing)
        ));

        route(
            &routes,
            &out,
            Frame::new(FrameType::Output, 2, proto::encode_output(0, b"y")),
        )
        .unwrap();
        route(
            &routes,
            &out,
            Frame::new(
                FrameType::Reply,
                0,
                br#"{"id":7,"result":{"ok":true}}"#.to_vec(),
            ),
        )
        .unwrap();
        assert_eq!(
            proto::parse_output(&fast_rx.recv().await.unwrap().payload)
                .unwrap()
                .1,
            b"y"
        );
        assert_eq!(
            reply_rx.try_recv().unwrap().unwrap(),
            serde_json::json!({"ok": true})
        );
        assert!(routes.lock().unwrap().ended.borrow().is_none());
        route(
            &routes,
            &out,
            Frame::new(FrameType::Closed, 1, br#"{"reason":"closed"}"#.to_vec()),
        )
        .unwrap();
        assert!(!routes.lock().unwrap().channels.contains_key(&1));
    }

    #[tokio::test]
    async fn event_overflow_ends_with_loss_and_invalidates_attachment_cursors() {
        let routes = routes();
        let (outgoing, _) = queue::channel(1024);
        let event = Numbered {
            seq: 1,
            event: proto::Event::Bell { id: "s".into() },
        };
        let payload = serde_json::to_vec(&event).unwrap();
        let (events, mut events_rx) = queue::channel(
            size_of::<queue::Queued<Numbered>>() + proto::HEADER_LEN + payload.len(),
        );
        let (frames, mut frames_rx) = queue::channel(1024);
        {
            let mut r = routes.lock().unwrap();
            r.events = Some(events);
            r.channels.insert(1, Channel::Open(frames));
        }
        route(
            &routes,
            &outgoing.downgrade(),
            Frame::new(FrameType::Event, 0, payload.clone()),
        )
        .unwrap();
        let reason = route(
            &routes,
            &outgoing.downgrade(),
            Frame::new(FrameType::Event, 0, payload),
        )
        .unwrap_err();
        assert!(matches!(reason, Error::Desync(_)));
        end_routes(&routes, reason);
        assert_eq!(events_rx.recv().await.unwrap().seq, 1);
        assert!(events_rx.recv().await.is_none());
        assert!(matches!(
            *routes.lock().unwrap().ended.borrow(),
            Some(Error::Desync(_))
        ));
        assert_eq!(
            frames_rx
                .recv()
                .await
                .unwrap()
                .json::<ErrorMessage>()
                .unwrap()
                .code,
            proto::ErrorCode::TooSlow
        );
        assert!(frames_rx.recv().await.is_none());
    }

    async fn connected(limits: Limits) -> (Connection, tokio::io::DuplexStream) {
        let (socket, mut peer) = tokio::io::duplex(64);
        let handshake = tokio::spawn(async move {
            let mut decoder = FrameDecoder::default();
            let mut buf = [0; 64];
            loop {
                let n = peer.read(&mut buf).await.unwrap();
                assert!(n > 0);
                decoder.push(&buf[..n]);
                if let Some((header, _)) = decoder.next_frame(1024).unwrap() {
                    assert_eq!(header.frame_type, FrameType::Hello);
                    break;
                }
            }
            let welcome = Welcome {
                version: proto::VERSION,
                server: proto::Peer {
                    name: "test".into(),
                    version: "0".into(),
                },
                engine: ghostty_vt::ENGINE.into(),
                incarnation: "test".into(),
                capabilities: vec![],
                limits,
            };
            peer.write_all(&encode_json_frame(FrameType::Welcome, 0, &welcome))
                .await
                .unwrap();
            peer
        });
        let conn = Connection::handshake(socket, hello("test", Some(ghostty_vt::ENGINE)))
            .await
            .unwrap();
        (conn, handshake.await.unwrap())
    }

    #[tokio::test]
    async fn oversized_requests_leave_other_replies_and_the_connection_intact() {
        let exact = r#"{"id":1,"method":"list","params":{"after":"€\n"}}"#;
        let limit = exact.len() as u64;
        for limits in [
            Limits {
                control_body: limit,
                ..Limits::default()
            },
            Limits {
                max_frame: limit,
                ..Limits::default()
            },
        ] {
            let (conn, mut peer) = connected(limits).await;
            let first = conn
                .begin("list", serde_json::json!({"after":"€\n"}))
                .unwrap();
            assert!(matches!(
                conn.begin("list", serde_json::json!({"after":"€\nx"})),
                Err(Error::Protocol(_))
            ));
            assert_eq!(conn.routes.lock().unwrap().pending.len(), 1);
            let next = conn.begin("list", serde_json::json!({})).unwrap();
            for reply in [first, next] {
                let mut header = [0; proto::HEADER_LEN];
                peer.read_exact(&mut header).await.unwrap();
                let header = proto::parse_header(&header, limit).unwrap();
                let mut payload = vec![0; header.length as usize];
                peer.read_exact(&mut payload).await.unwrap();
                let request: proto::Request = serde_json::from_slice(&payload).unwrap();
                assert_eq!(request.id, reply.id());
                let response = proto::Reply {
                    id: request.id,
                    result: true,
                };
                peer.write_all(&encode_json_frame(FrameType::Reply, 0, &response))
                    .await
                    .unwrap();
                assert_eq!(conn.finish(reply).await.unwrap(), true);
            }
        }
    }

    #[tokio::test]
    async fn outgoing_overflow_cancels_a_blocked_writer_and_pending_replies() {
        let (conn, mut peer) = connected(Limits::default()).await;
        let mut frames = conn
            .open(
                1,
                &Open {
                    session: "s".into(),
                    read_only: false,
                    viewport: None,
                    profile: None,
                    resume: None,
                },
            )
            .unwrap();
        let chunk = vec![b'x'; 64 * 1024];
        conn.send(FrameType::Input, 1, &chunk).unwrap();
        tokio::task::yield_now().await;
        let reply = conn.begin("list", serde_json::json!({})).unwrap();
        let mut sent = 1;
        loop {
            match conn.send(FrameType::Input, 1, &chunk) {
                Ok(()) => sent += 1,
                Err(Error::Desync(_)) => break,
                other => panic!("unexpected send result: {other:?}"),
            }
            assert!(sent <= OUTGOING_QUEUE_BYTES / chunk.len());
        }
        assert!(matches!(conn.ended(), Some(Error::Desync(_))));
        assert!(matches!(conn.finish(reply).await, Err(Error::Desync(_))));
        assert_eq!(
            frames
                .recv()
                .await
                .unwrap()
                .json::<ErrorMessage>()
                .unwrap()
                .code,
            proto::ErrorCode::TooSlow
        );
        assert!(frames.recv().await.is_none());
        let mut received = Vec::new();
        tokio::time::timeout(Duration::from_secs(10), peer.read_to_end(&mut received))
            .await
            .unwrap()
            .unwrap();
        assert!(received.len() <= 64, "the blocked writer was cancelled");
    }
}

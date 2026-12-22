use std::collections::HashMap;
use std::io;
use std::ops::ControlFlow;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::Duration;

use proto::catalog::{MethodAccess, method_access};
use proto::{
    ErrorCode, ErrorMessage, FrameDecoder, FrameType, Header, Hello, Open, Viewport, Welcome,
    encode_json_frame,
};
use tokio::io::{AsyncRead, AsyncReadExt, AsyncWrite, AsyncWriteExt};
use tokio::sync::{Notify, mpsc, oneshot};

use crate::attach::{self, ChannelState, Handle};
use crate::control;
use crate::registry::{Fail, Registry};
use crate::session::{self, Shared};

pub const HIGH_WATER: usize = 256 * 1024;

const FLUSH_TIMEOUT: Duration = Duration::from_secs(5);

pub(crate) enum Access {
    Control,
    Watch(Option<String>),
    Interact(Option<String>),
}

impl Access {
    fn session(&self) -> Option<&str> {
        match self {
            Self::Control => None,
            Self::Watch(session) | Self::Interact(session) => session.as_deref(),
        }
    }
}

struct Outgoing {
    frame: Vec<u8>,
    last: bool,
}

enum Writable {
    Ok { id: u64, session: Shared },
    Missing,
    ReadOnly,
}

#[derive(Clone)]
pub struct Writer {
    tx: mpsc::UnboundedSender<Outgoing>,
    queued: Arc<AtomicUsize>,
    drained: Arc<Notify>,
    max_frame: usize,
    overflow: Arc<Notify>,
    closing: Arc<AtomicBool>,
}

impl Writer {
    pub fn send(&self, frame: Vec<u8>) -> bool {
        if self.closing.load(Ordering::Acquire) {
            return false;
        }
        let queued = self.queued.fetch_add(frame.len(), Ordering::AcqRel) + frame.len();
        if queued > HIGH_WATER + 4 * self.max_frame {
            self.closing.store(true, Ordering::Release);
            self.overflow.notify_one();
        }
        self.tx.send(Outgoing { frame, last: false }).is_ok()
    }

    pub fn send_last(&self, frame: Vec<u8>) {
        if self.closing.swap(true, Ordering::AcqRel) {
            return;
        }
        let _ = self.tx.send(Outgoing { frame, last: true });
    }

    pub fn is_closed(&self) -> bool {
        self.closing.load(Ordering::Acquire) || self.tx.is_closed()
    }

    pub fn send_json<T: serde::Serialize>(
        &self,
        frame_type: FrameType,
        channel: u32,
        body: &T,
    ) -> bool {
        self.send(encode_json_frame(frame_type, channel, body))
    }

    pub fn reply(&self, id: i64, result: impl serde::Serialize) {
        let frame = encode_json_frame(FrameType::Reply, 0, &proto::Reply { id, result });
        self.send_reply(id, frame);
    }

    pub fn reply_raw(&self, id: i64, result: &serde_json::value::RawValue) {
        const MAX_OVERHEAD: usize = proto::HEADER_LEN + 37;
        let capacity = if cfg!(target_pointer_width = "64") {
            (result.get().len() + MAX_OVERHEAD).max(128)
        } else {
            128
        };
        let frame = proto::encode_json_frame_with_capacity(
            FrameType::Reply,
            0,
            &proto::Reply { id, result },
            capacity,
        );
        self.send_reply(id, frame);
    }

    fn send_reply(&self, id: i64, frame: Vec<u8>) {
        if frame.len() - proto::HEADER_LEN > self.max_frame {
            self.reject(
                id,
                (ErrorCode::LimitExceeded, "reply exceeds max_frame".into()),
            );
        } else {
            self.send(frame);
        }
    }

    fn error_frame(&self, channel: u32, id: Option<i64>, (code, message): Fail) -> Vec<u8> {
        let mut error = ErrorMessage { id, code, message };
        let frame = encode_json_frame(FrameType::Error, channel, &error);
        if frame.len() - proto::HEADER_LEN <= self.max_frame {
            return frame;
        }
        error.message = "error details exceed max_frame".into();
        encode_json_frame(FrameType::Error, channel, &error)
    }

    pub fn reject(&self, id: i64, fail: Fail) {
        self.send(self.error_frame(0, Some(id), fail));
    }

    pub fn error(&self, channel: u32, code: ErrorCode, message: impl Into<String>) {
        self.send(self.error_frame(channel, None, (code, message.into())));
    }

    pub fn over_high_water(&self) -> bool {
        self.queued.load(Ordering::Acquire) > HIGH_WATER
    }

    pub async fn drained(&self) {
        loop {
            let notified = self.drained.notified();
            tokio::pin!(notified);
            notified.as_mut().enable();
            if !self.over_high_water() {
                return;
            }
            notified.await;
        }
    }
}

pub async fn serve_connection<S: AsyncRead + AsyncWrite + Send + 'static>(
    stream: S,
    registry: Arc<Registry>,
    accepted: tokio::time::Instant,
) {
    let (stream, writer) = tokio::io::split(stream);
    let reader = StreamReader {
        stream,
        decoder: FrameDecoder::default(),
        buf: vec![0; 64 * 1024],
    };
    serve_with_access(reader, writer, registry, accepted, Access::Control).await;
}

pub(crate) trait FrameReader: Send {
    type Payload: AsRef<[u8]> + Send;
    fn read_frame(
        &mut self,
        max_frame: u64,
    ) -> impl Future<Output = io::Result<Option<(Header, Self::Payload)>>> + Send;
}

struct StreamReader<S> {
    stream: S,
    decoder: FrameDecoder,
    buf: Vec<u8>,
}

impl<S: AsyncRead + Unpin + Send> FrameReader for StreamReader<S> {
    type Payload = Vec<u8>;

    async fn read_frame(&mut self, max_frame: u64) -> io::Result<Option<(Header, Vec<u8>)>> {
        loop {
            if let Some(frame) = self.decoder.next_frame(max_frame).map_err(invalid)? {
                return Ok(Some(frame));
            }
            let n = self.stream.read(&mut self.buf).await?;
            if n == 0 {
                return Ok(None);
            }
            self.decoder.push(&self.buf[..n]);
        }
    }
}

pub(crate) fn invalid(error: impl Into<Box<dyn std::error::Error + Send + Sync>>) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, error)
}

pub(crate) trait FrameWriter: Send + 'static {
    fn send_frame(&mut self, frame: Vec<u8>) -> impl Future<Output = io::Result<()>> + Send;
    fn finish(&mut self) -> impl Future<Output = io::Result<()>> + Send;
}

impl<S: AsyncWrite + Send + 'static> FrameWriter for tokio::io::WriteHalf<S> {
    async fn send_frame(&mut self, frame: Vec<u8>) -> io::Result<()> {
        self.write_all(&frame).await?;
        self.flush().await
    }

    async fn finish(&mut self) -> io::Result<()> {
        self.shutdown().await
    }
}

pub(crate) async fn serve_with_access(
    mut reader: impl FrameReader,
    socket: impl FrameWriter,
    registry: Arc<Registry>,
    accepted: tokio::time::Instant,
    access: Access,
) {
    let limits = registry.config.limits;
    let (tx, rx) = mpsc::unbounded_channel::<Outgoing>();
    let writer = Writer {
        tx,
        queued: Arc::new(AtomicUsize::new(0)),
        drained: Arc::new(Notify::new()),
        max_frame: proto::cap(limits.max_frame),
        overflow: Arc::new(Notify::new()),
        closing: Arc::new(AtomicBool::new(false)),
    };
    let overflow = writer.overflow.clone();
    let shutdown = registry.shutdown.clone();
    let (close_tx, close_rx) = oneshot::channel::<()>();
    let mut write_task = tokio::spawn(write_queued(
        socket,
        rx,
        writer.queued.clone(),
        writer.drained.clone(),
        close_rx,
    ));
    let mut state = Connection {
        access,
        registry,
        writer,
        hello: None,
        subscribed: false,
        pending: control::Pending::default(),
        channels: HashMap::new(),
    };
    let hello_timeout =
        tokio::time::sleep_until(accepted + Duration::from_millis(limits.hello_timeout));
    tokio::pin!(hello_timeout);
    let mut flush = true;
    loop {
        let frame = tokio::select! {
            biased;
            () = state.writer.tx.closed() => break,
            () = overflow.notified() => {
                tracing::warn!("client stopped reading; closing");
                flush = false;
                break;
            }
            () = shutdown.cancelled() => break,
            () = &mut hello_timeout, if state.hello.is_none() => break,
            frame = reader.read_frame(limits.max_frame) => frame,
        };
        let (header, payload) = match frame {
            Err(e) if e.kind() == io::ErrorKind::InvalidData => {
                state.fatal(ErrorCode::ProtocolError, e.to_string());
                break;
            }
            Ok(None) | Err(_) => break,
            Ok(Some(frame)) => frame,
        };
        if state.receive(header, payload.as_ref()).await.is_break() {
            break;
        }
    }
    state.pending.lock().unwrap().clear();
    drop(state);
    if flush {
        let _ = close_tx.send(());
        if tokio::time::timeout(FLUSH_TIMEOUT, &mut write_task)
            .await
            .is_ok()
        {
            return;
        }
    }
    write_task.abort();
}

async fn write_queued(
    mut socket: impl FrameWriter,
    mut rx: mpsc::UnboundedReceiver<Outgoing>,
    queued: Arc<AtomicUsize>,
    drained: Arc<Notify>,
    mut close: oneshot::Receiver<()>,
) {
    loop {
        let Outgoing { frame, last } = tokio::select! {
            next = rx.recv() => match next {
                Some(next) => next,
                None => break,
            },
            _ = &mut close, if !rx.is_closed() => {
                rx.close();
                continue;
            }
        };
        let len = frame.len();
        if socket.send_frame(frame).await.is_err() {
            return;
        }
        if last {
            break;
        }
        if queued.fetch_sub(len, Ordering::AcqRel) - len <= HIGH_WATER {
            drained.notify_waiters();
        }
    }
    let _ = socket.finish().await;
}

struct Connection {
    access: Access,
    registry: Arc<Registry>,
    writer: Writer,
    hello: Option<Hello>,
    subscribed: bool,
    pending: control::Pending,
    channels: HashMap<u32, Handle>,
}

impl Connection {
    fn fatal(&self, code: ErrorCode, message: impl Into<String>) {
        self.writer
            .send_last(self.writer.error_frame(0, None, (code, message.into())));
    }

    async fn receive(&mut self, header: Header, payload: &[u8]) -> ControlFlow<()> {
        let limits = self.registry.config.limits;
        let Header {
            frame_type,
            channel,
            ..
        } = header;
        if frame_type.is_server()
            || !frame_type.allowed_on(channel)
            || (frame_type.is_json() && payload.len() > proto::cap(limits.control_body))
        {
            self.fatal(
                ErrorCode::ProtocolError,
                format!(
                    "{frame_type:?} on channel {channel} with {} bytes",
                    payload.len()
                ),
            );
            return ControlFlow::Break(());
        }
        if frame_type == FrameType::Hello {
            if self.hello.is_some() {
                self.fatal(ErrorCode::ProtocolError, "second HELLO");
                return ControlFlow::Break(());
            }
            return self.hello(payload);
        }
        if self.hello.is_none() {
            self.fatal(ErrorCode::ProtocolError, "frame before HELLO");
            return ControlFlow::Break(());
        }
        match frame_type {
            FrameType::Request => self.request(payload)?,
            FrameType::Open => self.open(channel, payload).await,
            FrameType::Input => self.input(channel, payload),
            FrameType::Viewport => self.viewport(channel, payload),
            FrameType::Close => {
                if let Some(handle) = self.handle(channel) {
                    handle.close();
                }
            }
            _ => {}
        }
        ControlFlow::Continue(())
    }

    fn hello(&mut self, payload: &[u8]) -> ControlFlow<()> {
        let raw = match serde_json::from_slice::<serde_json::Value>(payload) {
            Ok(raw) if raw.is_object() => raw,
            _ => {
                self.fatal(ErrorCode::ProtocolError, "malformed HELLO");
                return ControlFlow::Break(());
            }
        };
        if raw.get("version").and_then(serde_json::Value::as_u64) != Some(u64::from(proto::VERSION))
        {
            self.fatal(
                ErrorCode::VersionMismatch,
                format!("version {} is not {}", raw["version"], proto::VERSION),
            );
            return ControlFlow::Break(());
        }
        let hello = match serde_json::from_value::<Hello>(raw) {
            Ok(hello) => hello,
            Err(err) => {
                self.fatal(ErrorCode::InvalidRequest, format!("bad HELLO: {err}"));
                return ControlFlow::Break(());
            }
        };
        self.hello = Some(hello);
        self.writer.send_json(
            FrameType::Welcome,
            0,
            &Welcome {
                version: proto::VERSION,
                server: proto::Peer {
                    name: "clankermux".into(),
                    version: self.registry.config.version.clone(),
                },
                engine: ghostty_vt::ENGINE.into(),
                incarnation: self.registry.incarnation.clone(),
                capabilities: if self.access.session().is_some() {
                    vec!["session-scoped".into(), proto::ACTIVE_SIZE.into()]
                } else {
                    vec![proto::ACTIVE_SIZE.into()]
                },
                limits: self.registry.config.limits,
            },
        );
        ControlFlow::Continue(())
    }

    fn request(&mut self, payload: &[u8]) -> ControlFlow<()> {
        let request: proto::Request = match proto::decode_object(payload) {
            Ok(request) => request,
            Err(err) => {
                let message = format!("malformed request: {err}");
                if let Some(id) = serde_json::from_slice::<serde_json::Value>(payload)
                    .ok()
                    .and_then(|v| v.get("id")?.as_i64())
                {
                    self.writer.reject(id, (ErrorCode::InvalidRequest, message));
                    return ControlFlow::Continue(());
                }
                self.fatal(ErrorCode::InvalidRequest, message);
                return ControlFlow::Break(());
            }
        };
        if !self.permits(&request) {
            self.writer.reject(
                request.id,
                (
                    ErrorCode::ReadOnly,
                    "operation not allowed on this connection".into(),
                ),
            );
            return ControlFlow::Continue(());
        }
        let id = request.id;
        if let Err(fail) = control::dispatch(
            &self.registry,
            &self.writer,
            &self.pending,
            &mut self.subscribed,
            request,
        ) {
            self.writer.reject(id, fail);
        }
        ControlFlow::Continue(())
    }

    fn permits(&self, request: &proto::Request) -> bool {
        if let Some(session) = self.access.session()
            && (!matches!(
                request.method.as_str(),
                "inspect" | "read" | "tail" | "send"
            ) || request.params["session"].as_str() != Some(session))
        {
            return false;
        }
        match (&self.access, method_access(&request.method)) {
            (Access::Control, _) | (_, Some(MethodAccess::Watch)) => true,
            (Access::Interact(_), Some(MethodAccess::Interact)) => {
                let Some(id) = request.params["session"].as_str() else {
                    return false;
                };
                self.channels.values().any(|handle| {
                    !handle.read_only
                        && handle.state() == ChannelState::Open
                        && handle.session().is_some_and(|s| s.lock().unwrap().id == id)
                })
            }
            _ => false,
        }
    }

    fn handle(&self, channel: u32) -> Option<&Handle> {
        self.channels
            .get(&channel)
            .filter(|h| h.state() == ChannelState::Open)
    }

    fn end(&mut self, channel: u32, code: ErrorCode, message: String) {
        let taken = self
            .handle(channel)
            .is_some_and(|h| h.end(code, message.clone()).is_ok());
        if !taken {
            self.writer.error(channel, code, message);
        }
    }

    async fn open(&mut self, channel: u32, payload: &[u8]) {
        if let Some(previous) = self.channels.remove(&channel) {
            match previous.state() {
                ChannelState::Open => {
                    if previous
                        .end(ErrorCode::ChannelInUse, "channel in use".into())
                        .is_ok()
                    {
                        self.channels.insert(channel, previous);
                    } else {
                        self.writer
                            .error(channel, ErrorCode::ChannelInUse, "channel in use");
                    }
                    return;
                }
                ChannelState::Ending | ChannelState::Finished => previous.join().await,
            }
        }
        self.channels
            .retain(|_, h| h.state() != ChannelState::Finished);
        if self.registry.is_stopping() {
            self.writer
                .error(channel, ErrorCode::Internal, "server stopping");
            return;
        }
        let mut open: Open = match proto::decode_object(payload) {
            Ok(open) => open,
            Err(err) => {
                self.writer.error(
                    channel,
                    ErrorCode::InvalidRequest,
                    format!("malformed OPEN: {err}"),
                );
                return;
            }
        };
        if let Some(session) = self.access.session()
            && open.session != session
        {
            self.writer.error(
                channel,
                ErrorCode::InvalidRequest,
                "operation not allowed on this connection",
            );
            return;
        }
        if matches!(self.access, Access::Watch(_)) {
            open.read_only = true;
        }
        if let Some(size) = &open.viewport
            && let Err((code, message)) = session::check_size(size)
        {
            self.writer.error(channel, code, message);
            return;
        }
        let session = match self.registry.get(&open.session) {
            Ok(session) => session,
            Err((code, message)) => {
                self.writer.error(channel, code, message);
                return;
            }
        };
        let hello = self.hello.as_ref().expect("OPEN follows HELLO");
        let engine = hello.engine.as_deref();
        if engine != Some(ghostty_vt::ENGINE) {
            self.writer.error(
                channel,
                ErrorCode::EngineMismatch,
                format!("client engine {engine:?} is not {}", ghostty_vt::ENGINE),
            );
            return;
        }
        match attach::open(
            &self.registry,
            &self.writer,
            channel,
            &hello.client,
            open,
            &session,
        ) {
            Ok(handle) => {
                self.channels.insert(channel, handle);
            }
            Err((code, message)) => self.writer.error(channel, code, message),
        }
    }

    fn writable(&self, channel: u32) -> Writable {
        let Some(handle) = self.handle(channel) else {
            return Writable::Missing;
        };
        if handle.read_only {
            return Writable::ReadOnly;
        }
        match handle.session() {
            Some(session) => Writable::Ok {
                id: handle.id,
                session,
            },
            None => Writable::Missing,
        }
    }

    fn refuse_read_only(&self, channel: u32) {
        self.writer
            .error(channel, ErrorCode::ReadOnly, "attachment is read-only");
    }

    fn input(&mut self, channel: u32, payload: &[u8]) {
        let (id, session) = match self.writable(channel) {
            Writable::Ok { id, session } => (id, session),
            Writable::ReadOnly => return self.refuse_read_only(channel),
            Writable::Missing => return,
        };
        let pushed = {
            let mut s = session.lock().unwrap();
            let pushed = s.queue_input(payload.to_vec(), None);
            if pushed.is_ok()
                && let Some(a) = s.attached.iter_mut().find(|a| a.id == id)
            {
                a.last_input = Some(session::now());
            }
            pushed
        };
        if let Err((code, message)) = pushed {
            self.writer.error(channel, code, message);
        }
    }

    fn viewport(&mut self, channel: u32, payload: &[u8]) {
        if self.handle(channel).is_none() {
            return;
        }
        let viewport: Viewport = match proto::decode_object(payload) {
            Ok(viewport) => viewport,
            Err(err) => {
                self.end(
                    channel,
                    ErrorCode::InvalidRequest,
                    format!("malformed VIEWPORT: {err}"),
                );
                return;
            }
        };
        if let Err((code, message)) = session::check_size(&viewport.size) {
            self.end(channel, code, message);
            return;
        }
        let (id, session) = match self.writable(channel) {
            Writable::Ok { id, session } => (id, session),
            Writable::ReadOnly => return self.refuse_read_only(channel),
            Writable::Missing => return,
        };
        if let Err((code, message)) = session.lock().unwrap().running() {
            self.writer.error(channel, code, message);
            return;
        }
        session::report_viewport(&self.registry, &session, id, viewport);
    }
}

#[cfg(test)]
mod tests {
    use std::net::Shutdown;
    use std::os::fd::AsFd;
    use std::os::unix::net::UnixStream;

    use proto::{Event, Status};
    use serde_json::json;
    use testkit::{Client, event_where};
    use tokio::time::Instant;

    use super::*;

    #[tokio::test]
    async fn a_failed_reply_disconnects_an_idle_viewer() {
        let dir = tempfile::tempdir().unwrap();
        let socket = crate::AbsolutePath::new(&dir.path().join("sock")).unwrap();
        let registry = Registry::new(crate::Config {
            state_dir: dir.path().to_owned(),
            ..crate::default_config(socket)
        })
        .unwrap();
        let connect = || {
            let (server, peer) = tokio::net::UnixStream::pair().unwrap();
            let socket = UnixStream::from(server.as_fd().try_clone_to_owned().unwrap());
            registry
                .connections
                .spawn(serve_connection(server, registry.clone(), Instant::now()));
            (Client::over(peer), socket)
        };
        let (mut observer, _) = connect();
        observer.hello().await;
        let id = observer.create(json!({"argv": ["/bin/cat"]})).await.id;
        let (mut viewer, server) = connect();
        viewer.hello().await;
        viewer
            .open(
                1,
                json!({"session": id, "viewport": {"cols": 40, "rows": 8}}),
            )
            .await;
        let opened = viewer.bootstrap(1).await.attached.session;
        let owner = opened.size.owner.unwrap();
        observer.ok("subscribe", json!({})).await;

        server.shutdown(Shutdown::Write).unwrap();
        viewer
            .send_json(
                FrameType::Request,
                0,
                &json!({"id": 1, "method": "list", "params": {}}),
            )
            .await;
        let closed = event_where(&mut observer, |event| match event {
            Event::AttachmentClosed {
                channel, reason, ..
            } => Some((*channel, reason.clone())),
            _ => None,
        })
        .await;
        assert_eq!(closed, (owner, "disconnected".into()));
        let session = observer.inspect(&id).await;
        assert_eq!(session.attachments, []);
        assert_eq!(session.size.owner, None);
        assert_eq!(session.status, Status::Running);
        registry.stop().await;
    }
}

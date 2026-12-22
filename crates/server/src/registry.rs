mod runner;

use std::collections::{BTreeMap, VecDeque};
use std::fs::File;
use std::io;
use std::os::fd::OwnedFd;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, OnceLock, Weak};
use std::time::Duration;

use proto::{
    ClosedReason, ErrorCode, Event, Exit, FrameType, Limits, Numbered, OnExit, Page, SizePolicy,
    Status, StatusReason, SubscribeParams, Subscribed, encode_json_frame,
};
use rustix::process::Signal;
use tokio::io::unix::AsyncFd;
use tokio::sync::{Notify, mpsc};
use tokio::time::Instant;
use tokio_util::sync::CancellationToken;
use tokio_util::task::{TaskTracker, task_tracker::TaskTrackerToken};

use crate::cache::Recent;
use crate::commands::Commands;
use crate::connection::Writer;
use crate::log;
use crate::park;
use crate::pty;
use crate::records::{self, Records};
use crate::session::{
    Body, Effects, InputQueue, InputUnit, Live, Parked, PtyIo, SNAPSHOT_RETRY, Session, Shared,
    Unparked, blocking, check_size, default_color, now, snapshot_with_retry,
};
use crate::stream::Stream;

pub type Fail = (ErrorCode, String);

const RETAINED_FRAMES: u64 = 2;
const PAGE_MARGIN: usize = 4096;
const PTY_READ_BUDGET: usize = 256 * 1024;
const STOP_GRACE: Duration = Duration::from_secs(2);

pub struct Config {
    pub limits: Limits,
    pub shell: Vec<String>,
    pub home: PathBuf,
    pub version: String,
    pub state_dir: PathBuf,
    pub socket: AbsolutePath,
    pub park: ParkTiming,
    pub log_dir: Option<PathBuf>,
    pub preserve_env: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AbsolutePath(PathBuf);

impl AbsolutePath {
    pub fn new(path: &Path) -> io::Result<Self> {
        std::path::absolute(path).map(AbsolutePath)
    }
}

impl std::ops::Deref for AbsolutePath {
    type Target = Path;

    fn deref(&self) -> &Path {
        &self.0
    }
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct ParkTiming {
    pub interval: Duration,
    pub quiet: Duration,
    pub gap: Duration,
    pub busy: Duration,
}

impl Default for ParkTiming {
    fn default() -> Self {
        ParkTiming {
            interval: Duration::from_secs(300),
            quiet: Duration::from_secs(2),
            gap: Duration::from_secs(5),
            busy: Duration::from_secs(30),
        }
    }
}

impl ParkTiming {
    pub fn next_due(&self, changes: Unparked, parked_at: Option<Instant>) -> Instant {
        let due = (changes.latest + self.quiet).min(changes.first + self.busy);
        parked_at.map_or(due, |at| due.max(at + self.gap))
    }
}

/// Keep the Tokio runtime that creates this registry running through shutdown.
/// Immediate removal can join a busy save on that runtime without entering one
/// on the calling thread. Scheduling a grace period requires a caller runtime.
pub struct Registry {
    pub config: Config,
    pub incarnation: String,
    state: Mutex<State>,
    runtime: tokio::runtime::Handle,
    launches: TaskTracker,
    stop_commands: CancellationToken,
    pub(crate) shutdown: CancellationToken,
    pub(crate) attachments: TaskTracker,
    pub(crate) connections: TaskTracker,
    lock: File,
    catalog: OnceLock<proto::catalog::Catalog>,
    pub(crate) reads: Recent<crate::read::ReadKey, Box<serde_json::value::RawValue>>,
    pub(crate) snapshots: Recent<String, Vec<u8>>,
}

struct Slot {
    shared: Shared,
    published: u64,
    floor: Option<Box<(u64, proto::Session)>>,
}

impl Slot {
    fn new(shared: Shared) -> Self {
        Self {
            shared,
            published: 0,
            floor: None,
        }
    }

    fn observe(&mut self, issued: u64, row: &proto::Session) {
        if issued > self.published {
            self.floor = Some(Box::new((issued, row.clone())));
        }
    }

    fn select(&mut self, position: u64, row: &mut proto::Session) {
        self.published = self.published.checked_add(1).expect("publication overflow");
        if let Some(floor) = self.floor.take()
            && position <= floor.0
        {
            if self.published == floor.0 {
                *row = floor.1;
            } else {
                *row = floor.1.clone();
                self.floor = Some(floor);
            }
        } else {
            self.observe(position, row);
        }
    }
}

#[derive(Default)]
struct State {
    sessions: BTreeMap<String, runner::Entry>,
    subscribers: Vec<Writer>,
    seq: u64,
    retained: VecDeque<(u64, Vec<u8>)>,
    retained_bytes: usize,
}

impl State {
    fn terminal(&self, id: &str) -> Option<&Shared> {
        self.sessions.get(id).and_then(runner::Entry::terminal)
    }

    fn cursor(&self) -> (u64, u64) {
        let oldest = self.retained.front().map_or(self.seq + 1, |(seq, _)| *seq);
        (oldest, self.seq)
    }
}

impl Registry {
    pub fn new(config: Config) -> io::Result<Arc<Self>> {
        use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt};
        std::fs::DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(&config.state_dir)?;
        let lock_path = config.state_dir.join("lock");
        let lock = std::fs::OpenOptions::new()
            .write(true)
            .create(true)
            .truncate(false)
            .mode(0o600)
            .open(&lock_path)?;
        rustix::fs::flock(&lock, rustix::fs::FlockOperation::NonBlockingLockExclusive).map_err(
            |err| match err {
                rustix::io::Errno::WOULDBLOCK => io::Error::new(
                    io::ErrorKind::WouldBlock,
                    format!("another server holds {}", lock_path.display()),
                ),
                err => io::Error::from(err),
            },
        )?;
        let registry = Arc::new(Registry {
            config,
            incarnation: uuid::Uuid::new_v4().to_string(),
            state: Mutex::default(),
            runtime: tokio::runtime::Handle::current(),
            launches: TaskTracker::new(),
            stop_commands: CancellationToken::new(),
            shutdown: CancellationToken::new(),
            attachments: TaskTracker::new(),
            connections: TaskTracker::new(),
            lock,
            catalog: OnceLock::new(),
            reads: Recent::new(),
            snapshots: Recent::new(),
        });
        for loaded in park::load(&registry.sessions_dir()) {
            registry.restore(loaded);
        }
        let timer = Arc::downgrade(&registry);
        let shutdown = registry.shutdown.clone();
        let period = registry.config.park.interval;
        tokio::spawn(async move {
            let mut interval = tokio::time::interval(period);
            interval.tick().await;
            loop {
                tokio::select! {
                    _ = interval.tick() => {}
                    () = shutdown.cancelled() => return,
                }
                let Some(registry) = timer.upgrade() else {
                    return;
                };
                for session in registry.sessions() {
                    let running = session.lock().unwrap().status() == Status::Running;
                    if running {
                        registry.park(&session).await;
                    }
                }
            }
        });
        Ok(registry)
    }

    fn sessions(&self) -> Vec<Shared> {
        self.state
            .lock()
            .unwrap()
            .sessions
            .values()
            .filter_map(runner::Entry::terminal)
            .cloned()
            .collect()
    }

    pub(crate) fn is_stopping(&self) -> bool {
        self.launches.is_closed()
    }

    fn sessions_dir(&self) -> PathBuf {
        self.config.state_dir.join("sessions")
    }

    fn restore(&self, loaded: park::Loaded) {
        let park::Loaded {
            file,
            snapshot_path,
        } = loaded;
        let info = file.session;
        let records::Loaded { records, dropped } =
            Records::load(info.program_status.unwrap_or_default());
        let body = Body::Parked(Parked {
            cols: info.cols,
            rows: info.rows,
            title: info.title,
            pwd: info.pwd,
            offset: info.offset,
            marker: info.marker,
            snapshot_path,
        });
        let mut session = Session {
            id: info.id.clone(),
            label: info.label,
            argv: info.argv,
            cwd: info.cwd,
            on_exit: info.on_exit,
            created_at: info.created_at,
            exited_at: info.exited_at,
            exit: info.exit,
            size_policy: info.size.policy,
            records,
            commands: Commands::load(file.commands),
            ..Session::blank(&self.config.limits, body)
        };
        session.announced = crate::session::announced(&session.to_proto(false));
        self.state.lock().unwrap().sessions.insert(
            info.id.clone(),
            runner::Entry::Standalone(Slot::new(Arc::new(Mutex::new(session)))),
        );
        if !dropped.is_empty() {
            self.emit(Event::ProgramStatusRemoved {
                id: info.id,
                record_ids: dropped,
                reason: StatusReason::Restore,
            });
        }
    }

    pub async fn park(self: &Arc<Self>, session: &Shared) {
        self.park_if(session, false).await;
    }

    async fn park_if(self: &Arc<Self>, session: &Shared, changed: bool) {
        let park_lock = session.lock().unwrap().park_lock.clone();
        let _one_at_a_time = park_lock.lock().await;
        if self.is_stopping() {
            return;
        }
        let removed = {
            let s = session.lock().unwrap();
            if changed && s.unparked.is_none() {
                return;
            }
            s.removed.then(|| s.id.clone())
        };
        if let Some(id) = removed
            && !self
                .get(&id)
                .is_ok_and(|current| Arc::ptr_eq(&current, session))
        {
            return;
        }
        self.park_locked(session).await;
    }

    async fn park_locked(self: &Arc<Self>, session: &Shared) {
        let id = {
            let mut s = session.lock().unwrap();
            let changed = s.unparked.take().is_some();
            if s.managed {
                return;
            }
            if let Some(parked) = s.parked() {
                if changed {
                    let path = parked.snapshot_path.clone();
                    let label = s.label.clone();
                    let records = s.records.all();
                    drop(s);
                    if let Err(error) = blocking(|| park::rewrite_metadata(&path, label, records)) {
                        session.lock().unwrap().touch();
                        tracing::warn!(path = %path.display(), %error, "metadata not saved");
                    }
                }
                return;
            }
            s.parked_at = Some(Instant::now());
            s.id.clone()
        };
        let at = jiff::Timestamp::now();
        let taken = snapshot_with_retry(self, session, SNAPSHOT_RETRY, |s, bytes| {
            (bytes, s.park_file(at))
        })
        .await;
        let result = match taken {
            Ok(None) => return,
            Ok(Some((bytes, file))) => {
                let generation = {
                    let mut s = session.lock().unwrap();
                    s.last_generation = u64::try_from(at.as_millisecond())
                        .unwrap_or(0)
                        .max(s.last_generation + 1);
                    s.last_generation
                };
                blocking(|| park::write(&self.sessions_dir(), &file, generation, &bytes))
                    .map_err(|e| e.to_string())
            }
            Err(err) => Err(err.to_string()),
        };
        if session.lock().unwrap().gone() {
            park::remove(&self.sessions_dir(), &id);
        } else if let Err(error) = result {
            tracing::warn!(session = id, error, "park failed; previous files kept");
        }
    }

    pub async fn stop(self: &Arc<Self>) {
        self.launches.close();
        self.stop_commands.cancel();
        self.launches.wait().await;
        self.wait_for_commands().await;
        let mut parks = tokio::task::JoinSet::new();
        for session in self.sessions() {
            let registry = self.clone();
            parks.spawn(async move {
                let park_lock = session.lock().unwrap().park_lock.clone();
                let _one_at_a_time = park_lock.lock().await;
                let (id, gone) = {
                    let s = session.lock().unwrap();
                    (s.id.clone(), s.gone())
                };
                if gone {
                    park::remove(&registry.sessions_dir(), &id);
                } else {
                    registry.park_locked(&session).await;
                }
            });
        }
        while parks.join_next().await.is_some() {}
        for session in self.sessions() {
            let s = session.lock().unwrap();
            s.close_attachments(ClosedReason::Stopping);
            if let Ok(live) = s.running() {
                pty::signal(live.pgid, &live.slave_path, Signal::HUP);
            }
        }
        self.attachments.close();
        let _ = tokio::time::timeout(STOP_GRACE, self.attachments.wait()).await;
        self.shutdown.cancel();
        self.connections.close();
        let _ = tokio::time::timeout(STOP_GRACE, self.connections.wait()).await;
        let _ = rustix::fs::flock(&self.lock, rustix::fs::FlockOperation::Unlock);
    }

    pub fn catalog(&self) -> &proto::catalog::Catalog {
        self.catalog
            .get_or_init(|| proto::catalog::catalog(Some(&self.config.version)))
    }

    pub fn get(&self, id: &str) -> Result<Shared, Fail> {
        self.state
            .lock()
            .unwrap()
            .terminal(id)
            .cloned()
            .ok_or_else(|| (ErrorCode::NoSuchSession, format!("no session {id}")))
    }

    pub fn reply_page(&self, writer: &Writer, id: i64, after: Option<&str>) {
        let mut state = self.state.lock().unwrap();
        let page = self.page_of(&mut state, after);
        writer.reply(id, page);
    }

    pub fn subscribe(
        &self,
        writer: &Writer,
        id: i64,
        params: SubscribeParams,
        first: bool,
    ) -> bool {
        let mut state = self.state.lock().unwrap();
        let (oldest, latest) = state.cursor();
        let (result, replay) = match (params.after, params.incarnation) {
            (None, None) => {
                let page = self.page_of(&mut state, None);
                let subscribed = Subscribed {
                    sessions: Some(page.sessions),
                    next: page.next,
                    oldest,
                    latest,
                    gap: None,
                };
                (Ok(subscribed), None)
            }
            (Some(after), Some(incarnation)) => {
                let same = incarnation == self.incarnation;
                if !first {
                    (
                        Err((ErrorCode::InvalidRequest, "already subscribed".into())),
                        None,
                    )
                } else if same && after > latest {
                    let message = format!("after {after} is above the latest event, {latest}");
                    (Err((ErrorCode::InvalidRequest, message)), None)
                } else {
                    let gap = !same || after + 1 < oldest;
                    let subscribed = Subscribed {
                        sessions: None,
                        next: None,
                        oldest,
                        latest,
                        gap: Some(gap),
                    };
                    (Ok(subscribed), (!gap).then_some(after))
                }
            }
            _ => {
                let message = "after and incarnation go together".into();
                (Err((ErrorCode::InvalidRequest, message)), None)
            }
        };
        match result {
            Ok(subscribed) => writer.reply(id, subscribed),
            Err(fail) => {
                writer.reject(id, fail);
                return false;
            }
        }
        if !first {
            return false;
        }
        if let Some(after) = replay {
            for (_, bytes) in state.retained.iter().filter(|(seq, _)| *seq > after) {
                if !writer.send(bytes.clone()) {
                    return false;
                }
            }
        }
        state.subscribers.push(writer.clone());
        true
    }

    fn page_of(&self, state: &mut State, after: Option<&str>) -> Page {
        let page = proto::cap(self.config.limits.page);
        let budget = proto::cap(self.config.limits.max_frame).saturating_sub(PAGE_MARGIN);
        let mut sessions = Vec::new();
        let mut encoded = Vec::new();
        let mut bytes = 0;
        let mut more = false;
        for slot in state
            .sessions
            .range_mut::<str, _>((
                after.map_or(std::ops::Bound::Unbounded, std::ops::Bound::Excluded),
                std::ops::Bound::Unbounded,
            ))
            .filter_map(|(_, entry)| entry.slot_mut())
        {
            if sessions.len() == page {
                more = true;
                break;
            }
            let (session, issued) = {
                let s = slot.shared.lock().unwrap();
                (s.to_proto(false), s.issued)
            };
            encoded.clear();
            serde_json::to_writer(&mut encoded, &session).expect("serializable");
            bytes += encoded.len() + 1;
            if !sessions.is_empty() && bytes > budget {
                more = true;
                break;
            }
            slot.observe(issued, &session);
            sessions.push(session);
        }
        let next = more
            .then(|| sessions.last().map(|s| s.id.clone()))
            .flatten();
        Page { sessions, next }
    }

    pub fn emit(&self, event: Event) {
        let mut state = self.state.lock().unwrap();
        if let Event::SessionChanged { session } = &event
            && state.terminal(&session.id).is_none()
        {
            return;
        }
        self.publish(&mut state, event);
    }

    pub(crate) fn publish_summary(&self, source: &Shared, position: u64, mut event: Event) {
        let (Event::SessionChanged { session: row } | Event::SessionExited { session: row }) =
            &mut event
        else {
            unreachable!()
        };
        let mut state = self.state.lock().unwrap();
        let slot = state
            .sessions
            .get_mut(&row.id)
            .and_then(runner::Entry::slot_mut)
            .filter(|slot| Arc::ptr_eq(&slot.shared, source));
        if let Some(slot) = slot {
            slot.select(position, row);
        } else if matches!(event, Event::SessionChanged { .. }) {
            return;
        } else {
            drop(state);
            unreachable!("exit gate holds membership");
        }
        self.publish(&mut state, event);
    }

    fn insert_entry(&self, id: String, entry: runner::Entry, initial: Option<proto::Session>) {
        let mut state = self.state.lock().unwrap();
        state.sessions.insert(id, entry);
        if let Some(session) = initial {
            self.publish(&mut state, Event::SessionCreated { session });
        }
    }

    fn publish(&self, state: &mut State, event: Event) {
        state.seq += 1;
        let seq = state.seq;
        let bytes = encode_json_frame(FrameType::Event, 0, &Numbered { seq, event });
        state.subscribers.retain(|w| w.send(bytes.clone()));
        state.retained_bytes += bytes.len();
        state.retained.push_back((seq, bytes));
        let limits = &self.config.limits;
        while state.retained.len() as u64 > limits.events
            || state.retained_bytes as u64 > RETAINED_FRAMES * limits.max_frame
        {
            let Some((_, dropped)) = state.retained.pop_front() else {
                break;
            };
            state.retained_bytes -= dropped.len();
        }
    }

    pub fn emit_all(&self, events: Vec<Event>) {
        for event in events {
            self.emit(event);
        }
    }

    pub fn emit_session(&self, events: Vec<Event>, changed: Option<proto::Session>) {
        self.emit_all(events);
        if let Some(session) = changed {
            self.emit(Event::SessionChanged { session });
        }
    }

    pub fn create(
        self: &Arc<Self>,
        mut params: proto::CreateParams,
    ) -> Result<proto::Session, Fail> {
        let (launch, _admission) =
            self.prepare(params.argv.take(), params.cwd.take(), params.env.take())?;
        let log = self
            .config
            .log_dir
            .as_deref()
            .map(|dir| log::create(dir, &launch.id))
            .transpose()
            .map_err(internal)?;
        let (terminal, child) = self.terminal(launch, params)?;
        let log = log.map(keep_log);
        let shared = terminal.session.clone();
        let snapshot = self.register(&shared);
        let registry = self.clone();
        let id = snapshot.id.clone();
        tokio::spawn(async move {
            let result = runner::Output::Terminal(terminal)
                .wait(&registry, child, log, None)
                .await;
            if !result.incomplete
                && let Some(dir) = &registry.config.log_dir
                && let Err(error) = blocking(|| log::publish(dir, &id, &result))
            {
                tracing::error!(session = id, %error, "terminal exit status was not recorded");
            }
            registry.ended(&shared, result.exit);
        });
        Ok(snapshot)
    }

    fn prepare(
        &self,
        argv: Option<Vec<String>>,
        cwd: Option<String>,
        env: Option<BTreeMap<String, String>>,
    ) -> Result<(Launch, TaskTrackerToken), Fail> {
        let admission = self.launches.token();
        if self.is_stopping() {
            return Err((ErrorCode::Internal, "server stopping".into()));
        }
        let argv = argv.unwrap_or_else(|| self.config.shell.clone());
        let cwd = cwd.unwrap_or_else(|| self.config.home.to_string_lossy().into_owned());
        check_command(&argv, &cwd, env.as_ref(), &self.config.limits)?;
        let mut env = env.unwrap_or_default();
        if self.config.preserve_env {
            env.retain(|name, _| std::env::var_os(name).is_none());
        }
        Ok((
            Launch {
                id: uuid::Uuid::new_v4().to_string(),
                argv,
                cwd,
                env,
            },
            admission,
        ))
    }

    fn terminal(
        &self,
        launch: Launch,
        options: proto::CreateParams,
    ) -> Result<(Terminal, tokio::process::Child), Fail> {
        let limits = &self.config.limits;
        let Launch {
            id,
            argv,
            cwd,
            mut env,
        } = launch;
        let label = options.label.unwrap_or_default();
        if label.len() > proto::cap(limits.label) {
            return Err((ErrorCode::LimitExceeded, "label too long".into()));
        }
        let cols = options.cols.unwrap_or(80);
        let rows = options.rows.unwrap_or(24);
        check_size(&proto::Size {
            cols,
            rows,
            cell_width: None,
            cell_height: None,
        })?;
        env.entry("TERM".into())
            .or_insert_with(|| "xterm-ghostty".into());
        env.insert("CLANKERMUX_SESSION".into(), id.clone());
        env.insert(
            "CLANKERMUX_SOCKET".into(),
            self.config.socket.to_string_lossy().into_owned(),
        );

        let term = new_terminal(cols, rows, limits, &self.config.version).map_err(internal)?;
        let (pty, child) = pty::spawn(&argv, std::path::Path::new(&cwd), &env, cols, rows)
            .map_err(|e| spawn_error(&argv, e))?;
        let pid = child.id().expect("a just spawned child has a pid");
        let master = Arc::new(pty.master);
        let (input, input_rx) = InputQueue::new(proto::cap(limits.input_queue));
        let created = Instant::now();
        let body = Body::Live(Box::new(Live {
            pid: Some(pid),
            pgid: pid,
            term,
            stream: Stream::new(proto::cap(limits.ring), proto::cap(limits.markers)),
            pty: Some(PtyIo {
                master: master.clone(),
                input,
            }),
            slave_path: pty.slave_path,
            pending: None,
            timer_running: false,
            prompts: VecDeque::new(),
            last_output: created,
        }));
        let session = Session {
            id,
            label,
            argv,
            cwd,
            on_exit: options.on_exit.unwrap_or(OnExit::Remove),
            created_at: now(),
            size_policy: options.size_policy.unwrap_or(SizePolicy::Latest),
            unparked: Some(Unparked::at(created)),
            ..Session::blank(limits, body)
        };
        Ok((
            Terminal {
                session: Arc::new(Mutex::new(session)),
                master,
                input_rx,
            },
            child,
        ))
    }

    fn register(self: &Arc<Self>, shared: &Shared) -> proto::Session {
        let (snapshot, due) = {
            let session = shared.lock().unwrap();
            (session.to_proto(false), session.park_due.clone())
        };
        self.insert_entry(
            snapshot.id.clone(),
            runner::Entry::Standalone(Slot::new(shared.clone())),
            Some(snapshot.clone()),
        );
        tokio::spawn(park_when_due(
            Arc::downgrade(self),
            Arc::downgrade(shared),
            due,
            self.shutdown.clone(),
        ));
        snapshot
    }

    fn ended(self: &Arc<Self>, session: &Shared, exit: Exit) {
        let publication = Arc::new(Mutex::new(()));
        let publishing = publication.lock().unwrap();
        let mut s = session.lock().unwrap();
        s.exit_publication = Some(publication.clone());
        let snapshot = s.end(exit);
        let id = snapshot.id.clone();
        let remove = snapshot.on_exit == OnExit::Remove;
        let events = s.drain(session, Some(Event::SessionExited { session: snapshot }));
        drop(s);
        events.publish(self);
        drop(publishing);
        let _admission = remove.then(|| self.launches.token());
        if self.is_stopping() {
            return;
        }
        if remove {
            park::remove(&self.sessions_dir(), &id);
            self.remove_after_grace(id, None);
        } else {
            let registry = self.clone();
            let session = session.clone();
            tokio::spawn(async move { registry.park(&session).await });
        }
    }

    pub(crate) fn edit_metadata<T>(
        self: &Arc<Self>,
        id: &str,
        edit: impl FnOnce(&mut Session) -> (T, bool, Option<proto::Session>),
    ) -> Result<(T, Option<proto::Session>), Fail> {
        let session = self.get(id)?;
        let mut s = session.lock().unwrap();
        if self.is_stopping() {
            return Err(internal("server stopping"));
        }
        let (result, changed, summary) = edit(&mut s);
        let dirty = changed && !s.gone();
        if dirty {
            s.touch();
        }
        let park_now = dirty && s.status() != Status::Running;
        let events = s.changes(&session, summary);
        drop(s);
        let reply = events.change().cloned();
        events.publish_with(self, || {
            if park_now {
                let registry = self.clone();
                let session = session.clone();
                tokio::spawn(async move { registry.park_if(&session, true).await });
            }
        });
        Ok((result, reply))
    }

    fn remove_after_grace(self: &Arc<Self>, id: String, publication: Option<Arc<Mutex<()>>>) {
        let registry = self.clone();
        tokio::spawn(async move {
            tokio::time::sleep(Duration::from_millis(registry.config.limits.remove_grace)).await;
            let _admission = registry.launches.token();
            if !registry.is_stopping() {
                registry.remove_now(&id, publication);
            }
        });
    }

    pub fn remove(self: &Arc<Self>, id: &str) -> Result<(), Fail> {
        let _admission = self.launches.token();
        if self.is_stopping() {
            return Err((ErrorCode::Internal, "server stopping".into()));
        }
        let session = self.get(id)?;
        let (all_finished, publication) = {
            let mut s = session.lock().unwrap();
            if s.status() == Status::Running {
                return Err((ErrorCode::Running, "session is running".into()));
            }
            let all_finished = s.attachments_finished();
            if !all_finished {
                s.removed = true;
                s.close_finished_attachments(ClosedReason::Removed);
            }
            (all_finished, s.exit_publication.clone())
        };
        if all_finished {
            self.remove_now(id, publication);
        } else {
            self.remove_after_grace(id.to_string(), publication);
        }
        Ok(())
    }

    fn remove_now(&self, id: &str, publication: Option<Arc<Mutex<()>>>) {
        if let Some(publication) = publication {
            drop(publication.lock().unwrap());
        }
        let Some(session) = self.retire(id) else {
            return;
        };
        let saving = {
            let mut s = session.lock().unwrap();
            s.removed = true;
            s.close_attachments(ClosedReason::Removed);
            s.wake.notify_waiters();
            s.park_lock.clone()
        };
        if saving.try_lock().is_err() {
            self.launches
                .spawn_on(async move { drop(saving.lock().await) }, &self.runtime);
        }
        park::remove(&self.sessions_dir(), id);
        self.emit(Event::SessionRemoved { id: id.to_string() });
    }
}

struct Launch {
    id: String,
    argv: Vec<String>,
    cwd: String,
    env: BTreeMap<String, String>,
}

struct Terminal {
    session: Shared,
    master: Arc<AsyncFd<OwnedFd>>,
    input_rx: mpsc::UnboundedReceiver<InputUnit>,
}

fn keep_log(mut file: tempfile::NamedTempFile) -> File {
    file.disable_cleanup(true);
    file.into_file()
}

fn spawn_error(argv: &[String], e: io::Error) -> Fail {
    match e.kind() {
        io::ErrorKind::NotFound
        | io::ErrorKind::PermissionDenied
        | io::ErrorKind::NotADirectory => (
            ErrorCode::InvalidRequest,
            format!("cannot start {argv:?}: {e}"),
        ),
        _ => internal(e),
    }
}

fn check_command(
    argv: &[String],
    cwd: &str,
    env: Option<&BTreeMap<String, String>>,
    limits: &Limits,
) -> Result<(), Fail> {
    if cwd.len() > proto::cap(limits.text) {
        return Err((ErrorCode::LimitExceeded, "cwd too long".into()));
    }
    if argv.iter().map(String::len).sum::<usize>() > proto::cap(limits.control_body) {
        return Err((ErrorCode::LimitExceeded, "argv too long".into()));
    }
    if argv.is_empty()
        || argv
            .iter()
            .map(String::as_str)
            .chain([cwd])
            .any(|s| s.contains('\0'))
        || env
            .into_iter()
            .flatten()
            .any(|(k, v)| k.contains('\0') || v.contains('\0'))
    {
        return Err((
            ErrorCode::InvalidRequest,
            "argv must not be empty, and argv, cwd and env must not hold NUL".into(),
        ));
    }
    Ok(())
}

fn new_terminal(
    cols: u16,
    rows: u16,
    limits: &Limits,
    version: &str,
) -> ghostty_vt::Result<ghostty_vt::Terminal<Effects>> {
    let mut term = ghostty_vt::Terminal::with_handler(cols, rows, Effects::default())?;
    term.set_xtversion(&format!("clankermux {version}"));
    term.set_terminfo_name("xterm-ghostty")?;
    for kind in [
        ghostty_vt::ColorKind::Foreground,
        ghostty_vt::ColorKind::Background,
        ghostty_vt::ColorKind::Cursor,
    ] {
        term.set_color(kind, Some(default_color(kind)))?;
    }
    term.set_scrollback_max_bytes(proto::cap(limits.scrollback))?;
    term.set_continuation_max_bytes(proto::cap(limits.continuation))?;
    term.handler_mut().size = ghostty_vt::SizeReport {
        cols,
        rows,
        cell_width: None,
        cell_height: None,
    };
    Ok(term)
}

async fn read_output(
    registry: &Registry,
    session: Option<&Shared>,
    source: &AsyncFd<OwnedFd>,
    log: Option<File>,
    exited: &Notify,
) -> (u64, bool) {
    use tokio::io::AsyncWriteExt;
    let mut offset = 0;
    let mut incomplete = false;
    let deadline = async {
        exited.notified().await;
        tokio::time::sleep(Duration::from_millis(500)).await;
    };
    tokio::pin!(deadline);
    let mut log = log.map(tokio::fs::File::from_std);
    let mut buf = vec![0u8; 64 * 1024];
    let mut since_yield = 0;
    loop {
        let ready = tokio::select! {
            biased;
            () = &mut deadline => Err(io::ErrorKind::TimedOut.into()),
            ready = source.readable() => ready,
        };
        let Ok(mut guard) = ready else {
            incomplete = true;
            break;
        };
        match guard
            .try_io(|fd| rustix::io::read(fd.get_ref(), &mut buf).map_err(std::io::Error::from))
        {
            // EOF, or EIO: how Linux reports the slave side closing.
            Ok(Ok(0)) => break,
            Ok(Err(err)) if session.is_some() && err.raw_os_error() == Some(libc::EIO) => break,
            Ok(Err(err)) if err.kind() == io::ErrorKind::Interrupted => {}
            Ok(Err(err)) => {
                tracing::error!(error = %err, "command output read failed");
                incomplete = true;
                break;
            }
            Ok(Ok(n)) => {
                offset += n as u64;
                if let Some(file) = &mut log
                    && let Err(err) = file.write_all(&buf[..n]).await
                {
                    tracing::error!(error = %err, "command log write failed");
                    log = None;
                }
                if let Some(session) = session {
                    let events = {
                        let mut s = session.lock().unwrap();
                        s.output(&buf[..n]);
                        s.drain(session, None)
                    };
                    events.publish(registry);
                }
                if log.is_some() {
                    continue;
                }
                since_yield += n;
                if since_yield >= PTY_READ_BUDGET {
                    since_yield = 0;
                    tokio::task::yield_now().await;
                }
            }
            Err(_would_block) => {}
        }
    }
    let Some(mut file) = log else {
        return (offset, true);
    };
    if let Err(err) = file.flush().await {
        tracing::error!(error = %err, "command log flush failed");
        incomplete = true;
    }
    (offset, incomplete)
}

async fn write_input(master: Arc<AsyncFd<OwnedFd>>, mut rx: mpsc::UnboundedReceiver<InputUnit>) {
    while let Some(InputUnit {
        bytes,
        permit,
        done,
    }) = rx.recv().await
    {
        let mut written = 0;
        while written < bytes.len() {
            let Ok(mut guard) = master.writable().await else {
                return;
            };
            if guard.ready().is_write_closed() {
                return;
            }
            match guard.try_io(|fd| {
                rustix::io::write(fd.get_ref(), &bytes[written..]).map_err(std::io::Error::from)
            }) {
                Ok(Ok(0) | Err(_)) => return,
                Ok(Ok(n)) => written += n,
                Err(_would_block) => {}
            }
        }
        drop(permit);
        if let Some(done) = done {
            let _ = done.send(());
        }
    }
}

async fn park_when_due(
    registry: Weak<Registry>,
    session: Weak<Mutex<Session>>,
    due: Arc<Notify>,
    shutdown: CancellationToken,
) {
    loop {
        loop {
            let (Some(registry), Some(shared)) = (registry.upgrade(), session.upgrade()) else {
                return;
            };
            let deadline = {
                let s = shared.lock().unwrap();
                if s.status() != Status::Running {
                    return;
                }
                match s.unparked {
                    Some(changes) => registry.config.park.next_due(changes, s.parked_at),
                    None => break,
                }
            };
            if Instant::now() >= deadline {
                registry.park_if(&shared, true).await;
                break;
            }
            drop((registry, shared));
            tokio::select! {
                () = tokio::time::sleep_until(deadline) => {}
                () = shutdown.cancelled() => return,
            }
        }
        tokio::select! {
            () = due.notified() => {}
            () = shutdown.cancelled() => return,
        }
    }
}

fn exit_of(status: std::process::ExitStatus) -> Exit {
    use std::os::unix::process::ExitStatusExt;
    match status.signal() {
        Some(signal) => Exit::Signal {
            signal: pty::signal_name(signal),
        },
        None => Exit::Code {
            code: status.code().unwrap_or(-1),
        },
    }
}

pub fn internal(err: impl std::fmt::Display) -> Fail {
    (ErrorCode::Internal, err.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;
    use testkit::Client;

    const TIMING: ParkTiming = ParkTiming {
        interval: Duration::from_secs(300),
        quiet: Duration::from_secs(2),
        gap: Duration::from_secs(5),
        busy: Duration::from_secs(30),
    };

    fn test_registry(dir: &tempfile::TempDir) -> Arc<Registry> {
        let socket = AbsolutePath::new(&dir.path().join("sock")).unwrap();
        Registry::new(Config {
            state_dir: dir.path().to_owned(),
            ..crate::default_config(socket)
        })
        .unwrap()
    }

    async fn client(registry: &Arc<Registry>) -> Client {
        let (server, peer) = tokio::net::UnixStream::pair().unwrap();
        registry
            .connections
            .spawn(crate::connection::serve_connection(
                server,
                registry.clone(),
                Instant::now(),
            ));
        let mut client = Client::over(peer);
        client.hello().await;
        client
    }

    #[tokio::test]
    async fn metadata_reply_keeps_its_capture_when_a_page_replaces_the_publication() {
        use std::sync::mpsc::channel;
        use std::thread;

        let dir = tempfile::tempdir().unwrap();
        let registry = test_registry(&dir);
        let mut live = client(&registry).await;
        let id = live.create(json!({"argv": ["/bin/cat"]})).await.id;
        live.ok("subscribe", json!({})).await;
        let shared = registry.get(&id).unwrap();
        let timeout = Duration::from_secs(5);
        let (reply, newer) = thread::scope(|scope| {
            let (captured, ready) = channel();
            let (release, resume) = channel();
            let editor = &registry;
            let edit = scope.spawn(move || {
                editor.edit_metadata(&id, |s| {
                    s.label = "first".into();
                    let row = s.to_proto(false);
                    captured.send(()).unwrap();
                    resume.recv_timeout(timeout).unwrap();
                    ((), true, Some(row))
                })
            });
            ready.recv_timeout(timeout).unwrap();
            let mut state = registry.state.try_lock().unwrap();
            release.send(()).unwrap();
            let deadline = Instant::now() + timeout;
            let newer = loop {
                if let Ok(mut s) = shared.try_lock() {
                    s.label = "new".into();
                    let row = s.to_proto(false);
                    break s.changes(&shared, Some(row));
                }
                assert!(Instant::now() < deadline, "edit still holds session");
                thread::yield_now();
            };
            assert_eq!(registry.page_of(&mut state, None).sessions[0].label, "new");
            drop(state);
            let ((), reply) = edit.join().unwrap().unwrap();
            (reply.unwrap(), newer)
        });
        newer.publish(&registry);
        assert_eq!(reply.label, "first");
        for seq in 2..=3 {
            let frame = live.numbered().await;
            assert_eq!(frame.seq, seq);
            assert!(
                matches!(frame.event, Event::SessionChanged { session } if session.label == "new")
            );
        }
        drop(live);
        registry.stop().await;
    }

    #[tokio::test]
    async fn a_claim_overtakes_an_older_summary_and_repeating_it_is_silent() {
        let dir = tempfile::tempdir().unwrap();
        let registry = test_registry(&dir);
        let mut viewer = client(&registry).await;
        let id = viewer.create(json!({"argv": ["/bin/cat"]})).await.id;
        for channel in [7, 8] {
            viewer
                .open(
                    channel,
                    json!({"session":id,"viewport":{"cols":80,"rows":24}}),
                )
                .await;
            viewer.bootstrap(channel).await;
        }
        let mut observer = client(&registry).await;
        let start = observer.ok("subscribe", json!({})).await["latest"]
            .as_u64()
            .unwrap();
        let shared = registry.get(&id).unwrap();
        let delayed = {
            let mut s = shared.lock().unwrap();
            s.label = "delayed".into();
            let row = s.to_proto(false);
            s.changes(&shared, Some(row))
        };
        let claim = json!({"cols":80,"rows":24,"intent":"claim"});
        viewer.send_json(FrameType::Viewport, 7, &claim).await;
        let current = viewer.inspect(&id).await;
        assert_eq!(current.size.owner, Some(current.attachments[0].channel));
        let issued = shared.lock().unwrap().issued;
        viewer.send_json(FrameType::Viewport, 7, &claim).await;
        assert_eq!(viewer.inspect(&id).await, current);
        assert_eq!(shared.lock().unwrap().issued, issued);
        delayed.publish(&registry);
        for seq in start + 1..=start + 2 {
            let event = observer.numbered().await;
            assert_eq!(event.seq, seq);
            let Event::SessionChanged { session } = event.event else {
                panic!("expected a summary")
            };
            assert_eq!(session.size, current.size);
            assert_eq!(session.label, "delayed");
        }
        assert_eq!(
            observer.ok("subscribe", json!({})).await["latest"],
            start + 2
        );
        drop(viewer);
        drop(observer);
        registry.stop().await;
    }

    #[tokio::test]
    async fn pages_and_newer_offers_keep_delayed_changes_current() {
        let dir = tempfile::tempdir().unwrap();
        let registry = test_registry(&dir);
        let mut live = client(&registry).await;
        live.ok("subscribe", json!({})).await;
        let initial = live.create(json!({"argv": ["/bin/cat"]})).await;
        let shared = registry.get(&initial.id).unwrap();
        let change = |label: &str| {
            let mut s = shared.lock().unwrap();
            s.label = label.into();
            let row = s.to_proto(false);
            s.changes(&shared, Some(row))
        };
        let oldest = change("oldest");
        let middle = change("middle");
        live.ok("label", json!({"session": initial.id, "label": "latest"}))
            .await;
        middle.publish(&registry);
        let delayed = change("page");
        let before = live.ok("list", json!({})).await;
        shared.lock().unwrap().output(b"hello");
        let observed = live.ok("subscribe", json!({})).await;
        assert_eq!(before["sessions"][0]["offset"], 0);
        assert_eq!(observed["sessions"][0]["offset"], 5);
        delayed.publish(&registry);
        oldest.publish(&registry);
        change("oldest").publish(&registry);

        let mut resume = client(&registry).await;
        resume
            .ok(
                "subscribe",
                json!({"after": 0, "incarnation": registry.incarnation}),
            )
            .await;
        let mut rows = Vec::new();
        for seq in 1..=6 {
            let frame = live.numbered().await;
            assert_eq!(frame.seq, seq);
            assert_eq!(resume.numbered().await, frame);
            match frame.event {
                Event::SessionCreated { session } | Event::SessionChanged { session } => {
                    rows.push(session);
                }
                other => panic!("unexpected event: {other:?}"),
            }
        }
        assert_eq!(rows[0], initial);
        assert_eq!(rows[1].label, "latest");
        assert_eq!(rows[2], rows[1]);
        assert_eq!(json!(rows[3]), observed["sessions"][0]);
        assert_eq!(rows[4], rows[3]);
        assert_eq!(rows[5].label, "oldest");
        {
            let mut state = registry.state.lock().unwrap();
            let slot = state
                .sessions
                .get_mut(&initial.id)
                .unwrap()
                .slot_mut()
                .unwrap();
            assert!(slot.floor.is_none());
        }
        drop(resume);
        drop(live);
        registry.stop().await;
    }

    #[tokio::test]
    async fn close_drains_pending_errors_before_the_event_and_only_removal_skips_the_change() {
        let dir = tempfile::tempdir().unwrap();
        let registry = test_registry(&dir);
        for reason in [ClosedReason::Removed, ClosedReason::Closed] {
            let mut viewer = client(&registry).await;
            let id = viewer.create(json!({"argv": ["/bin/cat"]})).await.id;
            viewer.open(1, json!({"session": id})).await;
            viewer.bootstrap(1).await;
            viewer.ok("subscribe", json!({})).await;

            let shared = registry.get(&id).unwrap();
            let channel = {
                let s = shared.lock().unwrap();
                let a = &s.attached[0];
                s.close_attachments(reason);
                let close = a.close.upgrade().unwrap();
                assert!(
                    close
                        .send(crate::attach::Ending::Error(
                            ErrorCode::ChannelInUse,
                            "busy".into()
                        ))
                        .is_ok()
                );
                a.id
            };
            assert_eq!(viewer.expect_closed(1).await, reason);
            assert_eq!(viewer.expect_error(1).await, ErrorCode::ChannelInUse);
            assert_eq!(
                viewer.event().await,
                Event::AttachmentClosed {
                    id: id.clone(),
                    channel,
                    reason: reason.to_string(),
                }
            );
            if reason != ClosedReason::Removed {
                assert!(
                    matches!(viewer.event().await, Event::SessionChanged { session }
                    if session.id == id && session.attachments.is_empty())
                );
            }
            viewer
                .ok("label", json!({"session": id, "label": "next"}))
                .await;
            assert!(
                matches!(viewer.event().await, Event::SessionChanged { session }
                if session.id == id && session.label == "next")
            );
            let issued = shared.lock().unwrap().issued;
            let mut state = registry.state.lock().unwrap();
            let slot = state.sessions.get_mut(&id).unwrap().slot_mut().unwrap();
            assert_eq!(slot.published, issued);
            assert!(slot.floor.is_none());
        }
        registry.stop().await;
    }

    fn secs(n: u64) -> Duration {
        Duration::from_secs(n)
    }

    #[tokio::test]
    async fn stopping_during_an_accepted_edit_still_saves_it() {
        let dir = tempfile::tempdir().unwrap();
        let start = || {
            let socket = AbsolutePath::new(&dir.path().join("sock")).unwrap();
            Registry::new(Config {
                state_dir: dir.path().to_owned(),
                ..crate::default_config(socket)
            })
            .unwrap()
        };
        let first = start();
        let session = first
            .create(proto::CreateParams {
                argv: Some(vec!["/bin/cat".into()]),
                on_exit: Some(OnExit::Keep),
                ..Default::default()
            })
            .unwrap();
        first.stop().await;

        let registry = start();
        registry
            .edit_metadata(&session.id, |s| {
                s.label = "accepted".into();
                registry.launches.close();
                ((), true, None)
            })
            .unwrap();
        registry.stop().await;
        let saved = park::load(&registry.sessions_dir()).pop().unwrap();
        assert_eq!(saved.file.session.label, "accepted");
    }

    #[test]
    fn a_change_is_due_once_quiet() {
        let t0 = Instant::now();
        let changes = Unparked {
            first: t0,
            latest: t0 + secs(1),
        };
        assert_eq!(TIMING.next_due(changes, None), t0 + secs(3));
    }

    #[test]
    fn continuing_changes_are_due_when_busy() {
        let t0 = Instant::now();
        let changes = Unparked {
            first: t0,
            latest: t0 + secs(29),
        };
        assert_eq!(TIMING.next_due(changes, None), t0 + secs(30));
    }

    #[test]
    fn a_recent_park_holds_the_next_off_for_the_gap() {
        let t0 = Instant::now();
        assert_eq!(
            TIMING.next_due(Unparked::at(t0 + secs(1)), Some(t0)),
            t0 + secs(5)
        );
        assert_eq!(
            TIMING.next_due(Unparked::at(t0 + secs(10)), Some(t0)),
            t0 + secs(12)
        );
    }

    #[test]
    fn check_command_caps_argv_by_control_body_independently_of_text() {
        let limits = Limits {
            text: 32,
            control_body: 128,
            ..Limits::default()
        };
        assert!(
            check_command(
                &["/bin/sh".into(), "-c".into(), "a".repeat(64)],
                "/tmp",
                None,
                &limits
            )
            .is_ok()
        );
        assert_eq!(
            check_command(
                &[
                    "/bin/sh".into(),
                    "-c".into(),
                    "a".repeat(60),
                    "b".repeat(60)
                ],
                "/tmp",
                None,
                &limits
            ),
            Err((ErrorCode::LimitExceeded, "argv too long".into()))
        );
        assert_eq!(
            check_command(
                &["/bin/cat".into()],
                &format!("/tmp/{}", "a".repeat(32)),
                None,
                &limits
            ),
            Err((ErrorCode::LimitExceeded, "cwd too long".into()))
        );
    }
}

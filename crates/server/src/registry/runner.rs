use std::fs::File;
use std::os::fd::OwnedFd;
use std::sync::Arc;
use std::time::Duration;
use tokio::io::unix::AsyncFd;
use tokio::sync::Notify;

use proto::{ErrorCode, Event, Exit, FollowParams, Progress, RunParams, Started};
use rustix::process::{Pid, Signal};
use tokio::process::Child;
use tokio::sync::watch;
use tokio_util::sync::CancellationToken;

use super::{
    Fail, Registry, Terminal, exit_of, internal, keep_log, read_output, spawn_error, write_input,
};
use crate::log::{self, Completion};
use crate::pty;
use crate::session::{Shared, blocking};

const STOP_AFTER: Duration = Duration::from_secs(5);

pub(super) enum Entry {
    Standalone(Shared),
    Command {
        terminal: Option<Shared>,
        stop: CancellationToken,
        done: watch::Receiver<Option<Completion>>,
    },
}

impl Entry {
    pub(super) fn terminal(&self) -> Option<&Shared> {
        match self {
            Self::Standalone(session) => Some(session),
            Self::Command { terminal, .. } => terminal.as_ref(),
        }
    }
}

impl Registry {
    pub(crate) fn run(self: &Arc<Self>, p: RunParams) -> Result<Started, Fail> {
        let dir = self
            .config
            .log_dir
            .as_deref()
            .ok_or_else(|| (ErrorCode::InvalidRequest, "run requires --log-dir".into()))?;
        let launch = self.prepare(Some(p.argv), p.cwd, p.env)?;
        let id = launch.id.clone();
        let log = log::create(dir, &id).map_err(internal)?;
        let started = Started {
            session: id.clone(),
            log: log.path().to_string_lossy().into_owned(),
        };
        let (output, child) = if p.interactive {
            let (terminal, child) = self.terminal(launch, proto::CreateParams::default())?;
            (Output::Terminal(terminal), child)
        } else {
            let (reader, child) = pty::spawn_plain(&launch.argv, launch.cwd.as_ref(), &launch.env)
                .map_err(|e| spawn_error(&launch.argv, e))?;
            (Output::Pipe(reader), child)
        };
        let log = keep_log(log);
        let (done, rx) = watch::channel(None);
        let stop = CancellationToken::new();
        let registry = self.clone();
        let screen = match &output {
            Output::Terminal(term) => {
                term.session.lock().unwrap().managed = true;
                Some(term.session.clone())
            }
            Output::Pipe(_) => None,
        };
        {
            let mut state = self.state.lock().unwrap();
            if self.is_stopping() {
                stop.cancel();
            }
            state.sessions.insert(
                id.clone(),
                Entry::Command {
                    terminal: screen.clone(),
                    stop: stop.clone(),
                    done: rx,
                },
            );
        }
        if let Some(screen) = &screen {
            let session = screen.lock().unwrap().to_proto(false);
            self.emit(Event::SessionCreated { session });
        }
        tokio::spawn(async move {
            let mut result = output.wait(&registry, child, Some(log), Some(stop)).await;
            let dir = registry.config.log_dir.as_deref().unwrap();
            if let Err(error) = blocking(|| log::publish(dir, &id, &result)) {
                tracing::error!(session = id, %error, "could not save command result");
                result.unsaved = true;
            }
            let exit = result.exit.clone();
            done.send_replace(Some(result));
            if let Some(screen) = screen {
                registry.ended(&screen, exit);
            } else {
                registry.retire(&id);
            }
        });
        Ok(started)
    }

    pub(super) fn retire(&self, id: &str) -> Option<Shared> {
        let mut state = self.state.lock().unwrap();
        if let Entry::Command { terminal, done, .. } = state.sessions.get_mut(id)?
            && done.borrow().as_ref().is_some_and(|result| result.unsaved)
        {
            return terminal.take();
        }
        state.sessions.remove(id)?.terminal().cloned()
    }

    pub(crate) fn stop_command(&self, id: &str) -> Result<(), Fail> {
        let state = self.state.lock().unwrap();
        let Some(Entry::Command { stop, done, .. }) = state.sessions.get(id) else {
            return Err((ErrorCode::NoSuchSession, "no active command".into()));
        };
        if done.borrow().is_none() {
            stop.cancel();
        }
        Ok(())
    }

    pub(super) async fn shutdown_commands(&self) {
        let commands: Vec<_> = self
            .state
            .lock()
            .unwrap()
            .sessions
            .values()
            .filter_map(|entry| {
                if let Entry::Command { stop, done, .. } = entry {
                    stop.cancel();
                    Some(done.clone())
                } else {
                    None
                }
            })
            .collect();
        let _ = tokio::time::timeout(STOP_AFTER + super::STOP_GRACE, async {
            for mut done in commands {
                let _ = done.wait_for(Option::is_some).await;
            }
        })
        .await;
    }

    pub(crate) async fn follow(&self, p: FollowParams) -> Result<Progress, Fail> {
        let max = p.max_bytes.unwrap_or(proto::TAIL_MAX_BYTES);
        if !(1..=proto::TAIL_MAX_BYTES).contains(&max) || p.timeout_ms.unwrap_or(0) > 300_000 {
            return Err((
                ErrorCode::InvalidRequest,
                "invalid max_bytes or timeout_ms".into(),
            ));
        }
        let dir = self
            .config
            .log_dir
            .as_deref()
            .ok_or_else(|| (ErrorCode::NoSuchSession, "no command log".into()))?;
        let live = match self.state.lock().unwrap().sessions.get(&p.session) {
            Some(Entry::Command { done, .. }) => Some(done.clone()),
            _ => None,
        };
        let completion = if let Some(mut done) = live {
            if let Some(ms) = p.timeout_ms.filter(|ms| *ms > 0) {
                let _ =
                    tokio::time::timeout(Duration::from_millis(ms), done.wait_for(Option::is_some))
                        .await;
            }
            let closed = done.has_changed().is_err();
            let result = done.borrow().clone();
            if closed && result.is_none() {
                return Err(internal("command ended without a result"));
            }
            result
        } else {
            Some(blocking(|| log::completion(dir, &p.session))?)
        };
        blocking(|| log::progress(dir, &p.session, completion, p.after, max))
    }
}

pub(super) enum Output {
    Terminal(Terminal),
    Pipe(AsyncFd<OwnedFd>),
}

impl Output {
    pub(super) async fn wait(
        self,
        registry: &Registry,
        mut child: Child,
        log: Option<File>,
        stop: Option<CancellationToken>,
    ) -> Completion {
        let (source, session, writer) = match self {
            Self::Terminal(t) => {
                let writer = tokio::spawn(write_input(t.master.clone(), t.input_rx));
                (t.master, Some(t.session), Some(writer))
            }
            Self::Pipe(reader) => (Arc::new(reader), None, None),
        };
        let exited = Notify::new();
        let wait = async {
            let exit = if let Some(token) = stop {
                let exit = supervise(child, token).await;
                exited.notify_one();
                exit
            } else {
                child.wait().await.map_or(Exit::Code { code: -1 }, exit_of)
            };
            if let Some(session) = &session {
                session.lock().unwrap().live_mut().unwrap().pid = None;
            }
            exit
        };
        let read = async {
            let result = read_output(registry, session.as_ref(), &source, log, &exited).await;
            if let Some(writer) = writer {
                writer.abort();
                let _ = writer.await;
            }
            result
        };
        let ((offset, incomplete), exit) = tokio::join!(read, wait);
        Completion {
            exit,
            offset,
            incomplete,
            unsaved: false,
        }
    }
}

async fn supervise(mut child: Child, stop: CancellationToken) -> Exit {
    let leader = Pid::from_raw(child.id().unwrap().cast_signed()).unwrap();
    let status = tokio::select! {
        status = child.wait() => status,
        () = stop.cancelled() => {
            blocking(|| pty::signal_command(leader, Signal::TERM));
            if let Ok(status) = tokio::time::timeout(STOP_AFTER, child.wait()).await {
                status
            } else {
                blocking(|| pty::signal_command(leader, Signal::KILL));
                child.wait().await
            }
        }
    };
    blocking(|| pty::signal_command(leader, Signal::KILL));
    status.map_or(Exit::Code { code: -1 }, exit_of)
}

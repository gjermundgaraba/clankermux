use std::fs::File;
use std::sync::Arc;
use std::time::Duration;

use proto::{ErrorCode, Event, Exit, FollowParams, Progress, RunParams, Started};
use rustix::process::{Pid, Signal};
use tokio::process::Child;
use tokio::sync::watch;
use tokio_util::sync::CancellationToken;

use super::{Fail, PtyEnd, Registry, Terminal, exit_of, internal, keep_log, read_pty, spawn_error};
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
        let (terminal, child) = if p.interactive {
            let (terminal, child) = self.terminal(launch, proto::CreateParams::default())?;
            (Some(terminal), child)
        } else {
            let child = pty::spawn_plain(
                &launch.argv,
                launch.cwd.as_ref(),
                &launch.env,
                log.as_file(),
            )
            .map_err(|e| spawn_error(&launch.argv, e))?;
            (None, child)
        };
        let log = keep_log(log);
        let (done, rx) = watch::channel(None);
        let stop = CancellationToken::new();
        let registry = self.clone();
        let screen = terminal.as_ref().map(|term| {
            term.session.lock().unwrap().managed = true;
            term.session.clone()
        });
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
            let result = if let Some(terminal) = terminal {
                terminal.wait(&registry, child, Some(log), Some(stop)).await
            } else {
                let exit = supervise(child, stop).await;
                let len = blocking(|| log.metadata()).map(|stat| stat.len());
                Completion {
                    exit,
                    incomplete: len.is_err(),
                    offset: len.unwrap_or(0),
                }
            };
            let dir = registry.config.log_dir.as_deref().unwrap();
            if let Err(error) = blocking(|| log::publish(dir, &id, &result)) {
                tracing::error!(session = id, %error, "could not save command result");
            }
            if let Some(screen) = screen {
                registry.ended(&screen, result.exit.clone());
            } else {
                registry.state.lock().unwrap().sessions.remove(&id);
            }
            done.send_replace(Some(result));
        });
        Ok(started)
    }

    pub(crate) fn stop_command(&self, id: &str) -> Result<(), Fail> {
        let state = self.state.lock().unwrap();
        let Some(Entry::Command { stop, .. }) = state.sessions.get(id) else {
            return Err((ErrorCode::NoSuchSession, "no active command".into()));
        };
        stop.cancel();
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
            done.borrow().clone()
        } else {
            Some(blocking(|| log::completion(dir, &p.session))?)
        };
        blocking(|| log::progress(dir, &p.session, completion, p.after, max))
    }
}

impl Terminal {
    pub(super) async fn wait(
        self,
        registry: &Registry,
        mut child: Child,
        log: Option<File>,
        stop: Option<CancellationToken>,
    ) -> Completion {
        let session = self.session;
        let wait = async {
            let exit = match stop {
                Some(token) => supervise(child, token).await,
                None => child.wait().await.map_or(Exit::Code { code: -1 }, exit_of),
            };
            session.lock().unwrap().live_mut().unwrap().pid = None;
            exit
        };
        let (end, exit) = tokio::join!(
            read_pty(registry, &session, self.master, self.input_rx, log),
            wait
        );
        let offset = session.lock().unwrap().cursor().offset;
        Completion {
            exit,
            offset,
            incomplete: matches!(end, PtyEnd::Unlogged),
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

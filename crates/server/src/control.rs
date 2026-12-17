use std::collections::HashMap;
use std::sync::{Arc, Mutex};
use std::time::Duration;

use base64::Engine as _;
use ghostty_vt::keys::{KeyEncoder, KeyPress, encode_paste};
use proto::catalog::Call;
use proto::{Closed, ClosedReason, ErrorCode, Event, Request, Sent, Size, Viewport};
use rustix::process::Signal;
use serde::Serialize;
use tokio::sync::oneshot;

use crate::attach::Ending;
use crate::connection::Writer;
use crate::pty;
use crate::read;
use crate::registry::{Fail, Registry, internal};
use crate::session::{self, Source};
use crate::wait::{self, Facts, Waiter};

pub type Pending = Arc<Mutex<PendingMap>>;

#[derive(Default)]
pub struct PendingMap {
    by_id: HashMap<i64, (u64, oneshot::Sender<()>)>,
    serial: u64,
}

impl PendingMap {
    pub fn clear(&mut self) {
        self.by_id.clear();
    }
}

struct Claim {
    id: i64,
    serial: u64,
}

fn finish(
    pending: &Pending,
    writer: &Writer,
    claim: &Claim,
    outcome: Result<impl Serialize, Fail>,
) {
    let mut pending = pending.lock().unwrap();
    if pending
        .by_id
        .get(&claim.id)
        .is_some_and(|(serial, _)| *serial == claim.serial)
    {
        pending.by_id.remove(&claim.id);
        match outcome {
            Ok(result) => writer.reply(claim.id, result),
            Err(fail) => writer.reject(claim.id, fail),
        }
    }
}

fn spawn_wait<T: Serialize>(
    pending: &Pending,
    writer: &Writer,
    (claim, stop): (Claim, oneshot::Receiver<()>),
    wait: impl Future<Output = Result<T, Fail>> + Send + 'static,
) {
    let (pending, writer) = (pending.clone(), writer.clone());
    tokio::spawn(async move {
        let outcome = tokio::select! {
            biased;
            _ = stop => return,
            outcome = wait => outcome,
        };
        finish(&pending, &writer, &claim, outcome);
    });
}

fn register(pending: &Pending, id: i64) -> (Claim, oneshot::Receiver<()>) {
    let (stop_tx, stop) = oneshot::channel();
    let mut pending = pending.lock().unwrap();
    pending.serial += 1;
    let serial = pending.serial;
    pending.by_id.insert(id, (serial, stop_tx));
    (Claim { id, serial }, stop)
}

pub fn dispatch(
    registry: &Arc<Registry>,
    writer: &Writer,
    pending: &Pending,
    subscribed: &mut bool,
    request: Request,
) -> Result<(), Fail> {
    let id = request.id;
    let call = Call::parse(&request.method, request.params)
        .ok_or_else(|| {
            (
                ErrorCode::InvalidRequest,
                format!("unknown method {}", request.method),
            )
        })?
        .map_err(|e| (ErrorCode::InvalidRequest, format!("bad params: {e}")))?;
    match call {
        Call::Send(p) => send(registry, writer, pending, id, p)?,
        Call::Wait(p) => wait(registry, writer, pending, id, p)?,
        Call::List(p) => registry.reply_page(writer, id, p.after.as_deref()),
        Call::Subscribe(p) => {
            *subscribed |= registry.subscribe(writer, id, p, !*subscribed);
        }
        Call::Cancel(p) => writer.reply(id, cancel(writer, pending, id, &p)),
        Call::Run(p) => writer.reply(id, registry.run(p)?),
        Call::Stop(p) => {
            registry.stop_command(&p.session)?;
            writer.reply(id, proto::Empty {});
        }
        Call::Follow(p) => {
            let registry = registry.clone();
            spawn_wait(pending, writer, register(pending, id), async move {
                registry.follow(p).await
            });
        }
        Call::Create(p) => writer.reply(id, registry.create(p)?),
        Call::Inspect(p) => {
            let session = registry.get(&p.session)?;
            let out = session.lock().unwrap().to_proto(true);
            writer.reply(id, out);
        }
        Call::End(p) => writer.reply(id, send_signal(registry, &p.session, Signal::HUP)?),
        Call::Signal(p) => {
            let signal = pty::signal_by_name(&p.signal).ok_or_else(|| {
                (
                    ErrorCode::InvalidRequest,
                    format!("unknown signal {}", p.signal),
                )
            })?;
            writer.reply(id, send_signal(registry, &p.session, signal)?);
        }
        Call::Remove(p) => {
            registry.remove(&p.session)?;
            writer.reply(id, proto::Empty {});
        }
        Call::Ack(p) => writer.reply(id, ack(registry, &p)?),
        Call::Label(p) => writer.reply(id, label(registry, p)?),
        Call::Resize(p) => writer.reply(id, resize(registry, &p)?),
        Call::Detach(p) => writer.reply(id, detach(registry, &p)?),
        Call::Describe(p) => {
            let catalog = registry.catalog();
            match p.method {
                None => writer.reply(id, catalog),
                Some(name) => {
                    let method = catalog
                        .describe(&name)
                        .ok_or_else(|| (ErrorCode::InvalidRequest, format!("no method {name}")))?;
                    writer.reply(id, method);
                }
            }
        }
        Call::Read(p) => writer.reply(id, read::read(registry, p)?.as_ref()),
        Call::Record(p) => writer.reply(id, read::record(registry, &p)?),
        Call::Tail(p) => writer.reply(id, read::tail(registry, &p)?),
    }
    Ok(())
}

fn cancel(
    writer: &Writer,
    pending: &Pending,
    id: i64,
    p: &proto::CancelParams,
) -> proto::Cancelled {
    let mut pending = pending.lock().unwrap();
    let cancelled = pending.by_id.remove(&p.id).is_some();
    if cancelled {
        writer.reject(
            p.id,
            (ErrorCode::Cancelled, format!("cancelled by request {id}")),
        );
    }
    proto::Cancelled { cancelled }
}

enum Payload {
    Bytes(Vec<u8>),
    Keys(Vec<KeyPress>),
}

fn payload(p: &mut proto::SendParams) -> Result<Payload, Fail> {
    let invalid = |m: String| (ErrorCode::InvalidRequest, m);
    match (p.text.take(), p.keys.take(), p.data.take()) {
        (Some(text), None, None) => Ok(Payload::Bytes(text.into_bytes())),
        (None, Some(keys), None) => {
            if p.paste {
                return Err(invalid("paste takes text or data, not keys".into()));
            }
            keys.iter()
                .map(|name| {
                    KeyPress::parse(name).ok_or_else(|| invalid(format!("unknown key {name:?}")))
                })
                .collect::<Result<_, _>>()
                .map(Payload::Keys)
        }
        (None, None, Some(data)) => base64::engine::general_purpose::STANDARD
            .decode(&data)
            .map(Payload::Bytes)
            .map_err(|e| invalid(format!("data is not base64: {e}"))),
        _ => Err(invalid(
            "send takes exactly one of text, keys and data".into(),
        )),
    }
}

fn send(
    registry: &Arc<Registry>,
    writer: &Writer,
    pending: &Pending,
    id: i64,
    mut p: proto::SendParams,
) -> Result<(), Fail> {
    let payload = payload(&mut p)?;
    let facts = match p.wait {
        Some(w) => Some((Facts::new(w.until)?, w.timeout_ms)),
        None => None,
    };
    let session = registry.get(&p.session)?;
    let mut s = session.lock().unwrap();
    let live = s.running()?;
    let bytes = match payload {
        Payload::Bytes(bytes) if p.paste => {
            encode_paste(&bytes, live.term.mode(2004).unwrap_or(false)).map_err(internal)?
        }
        Payload::Bytes(bytes) => bytes,
        Payload::Keys(keys) => {
            let mut encoder = KeyEncoder::new().map_err(internal)?;
            let mut bytes = Vec::new();
            for key in &keys {
                bytes.extend(encoder.encode(&live.term, key).map_err(internal)?);
            }
            bytes
        }
    };
    let at = s.cursor();
    let armed = facts.map(|(facts, timeout)| {
        (
            Waiter::for_send(facts, &s),
            timeout.map(Duration::from_millis),
        )
    });
    let (done, written) = oneshot::channel();
    s.queue_input(bytes, Some(done))?;
    let claim = armed.as_ref().map(|_| register(pending, id));
    let previous = s.send_chain.take();
    let (writer, pending) = (writer.clone(), pending.clone());
    let shared = session.clone();
    s.send_chain = Some(tokio::spawn(async move {
        if let Some(previous) = previous {
            let _ = previous.await;
        }
        if written.await.is_err() {
            let fail = internal("the PTY refused the bytes");
            match claim {
                Some((claim, _)) => finish(&pending, &writer, &claim, Err::<Sent, _>(fail)),
                None => writer.reject(id, fail),
            }
            return;
        }
        let (Some((waiter, timeout)), Some(claim)) = (armed, claim) else {
            writer.reply(id, Sent { at, wait: None });
            return;
        };
        let answer = move |waited| Sent {
            at,
            wait: Some(waited),
        };
        spawn_wait(&pending, &writer, claim, async move {
            wait::run(&shared, waiter, timeout).await.map(answer)
        });
    }));
    Ok(())
}

fn wait(
    registry: &Arc<Registry>,
    writer: &Writer,
    pending: &Pending,
    id: i64,
    p: proto::WaitParams,
) -> Result<(), Fail> {
    let facts = Facts::new(p.until)?;
    let session = registry.get(&p.session)?;
    let waiter = Waiter::new(facts, wait::anchor(&session.lock().unwrap(), p.after)?);
    let timeout = p.timeout_ms.map(Duration::from_millis);
    let claim = register(pending, id);
    spawn_wait(pending, writer, claim, async move {
        wait::run(&session, waiter, timeout).await
    });
    Ok(())
}

fn send_signal(registry: &Registry, id: &str, signal: Signal) -> Result<proto::Empty, Fail> {
    let session = registry.get(id)?;
    let (pgid, slave) = {
        let s = session.lock().unwrap();
        let live = s.running()?;
        (live.pgid, live.slave_path.clone())
    };
    if pty::signal(pgid, &slave, signal) {
        Ok(proto::Empty {})
    } else {
        Err((ErrorCode::SignalFailed, "no process to signal".into()))
    }
}

fn ack(registry: &Arc<Registry>, p: &proto::AckParams) -> Result<proto::Acked, Fail> {
    let session = registry.get(&p.session)?;
    let (record_ids, events) = {
        let mut s = session.lock().unwrap();
        let record_ids = s.ack(p.record_ids.as_deref());
        (record_ids, s.take_events())
    };
    registry.emit_all(events);
    if !record_ids.is_empty() {
        registry.metadata_changed(&session);
    }
    Ok(proto::Acked { record_ids })
}

fn label(registry: &Arc<Registry>, p: proto::LabelParams) -> Result<proto::Session, Fail> {
    if p.label.len() > proto::cap(registry.config.limits.label) {
        return Err((ErrorCode::LimitExceeded, "label too long".into()));
    }
    let session = registry.get(&p.session)?;
    let out = {
        let mut s = session.lock().unwrap();
        s.label = p.label;
        s.to_proto(false)
    };
    registry.metadata_changed(&session);
    registry.emit(Event::SessionChanged {
        session: out.clone(),
    });
    Ok(out)
}

fn resize(registry: &Registry, p: &proto::ResizeParams) -> Result<proto::Empty, Fail> {
    if p.cols.is_none() && p.rows.is_none() && p.policy.is_none() {
        return Err((
            ErrorCode::InvalidRequest,
            "cols, rows or policy is needed".into(),
        ));
    }
    if p.cols == Some(0) || p.rows == Some(0) {
        return Err((
            ErrorCode::InvalidRequest,
            "cols and rows must be at least 1".into(),
        ));
    }
    let session = registry.get(&p.session)?;
    let mut s = session.lock().unwrap();
    s.running()?;
    let mut changed = p.policy.is_some_and(|policy| s.set_policy(policy));
    if p.cols.is_some() || p.rows.is_some() {
        let current = s.size();
        let report = Viewport {
            size: Size {
                cols: p.cols.unwrap_or(current.cols),
                rows: p.rows.unwrap_or(current.rows),
                cell_width: None,
                cell_height: None,
            },
            profile: None,
        };
        changed |= s.apply_report(report, Source::Resize);
    }
    let changed = changed.then(|| s.to_proto(false));
    let events = s.take_events();
    drop(s);
    registry.emit_session(events, changed);
    Ok(proto::Empty {})
}

fn detach(registry: &Registry, p: &proto::DetachParams) -> Result<proto::Empty, Fail> {
    if p.reason
        .as_ref()
        .is_some_and(|r| r.len() > proto::cap(registry.config.limits.text))
    {
        return Err((ErrorCode::LimitExceeded, "reason too long".into()));
    }
    let session = registry.get(&p.session)?;
    let s = session.lock().unwrap();
    let attachment = s
        .attached
        .iter()
        .find(|a| a.id == p.channel)
        .ok_or_else(|| {
            (
                ErrorCode::NoSuchAttachment,
                format!("no attachment {} on session {}", p.channel, p.session),
            )
        })?;
    if let Some(close) = attachment.close.upgrade() {
        let _ = close.send(Ending::Closed(Closed {
            reason: ClosedReason::Detached,
            message: p.reason.as_deref().map(session::printable),
        }));
    }
    Ok(proto::Empty {})
}
